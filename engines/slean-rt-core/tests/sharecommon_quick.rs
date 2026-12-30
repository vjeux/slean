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

/// spec 043 FR20: whether a string is the text of a file is known by its header, and says nothing of the string: two of the same letters are one, and have one hash, whichever of them is a
/// file's. (That a string's bytes may be no text is its own.) A copy that's made of an object whatever it is keeps both marks.
#[test]
fn a_string_is_the_same_whether_it_is_a_files_or_not() {
    use slean_rt_core::sharecommon::{lean_sharecommon_eq, lean_sharecommon_hash};
    // SAFETY: strings made and owned here; nothing else holds them.
    unsafe {
        let [own, other, no_text] = [(); 3].map(|()| {
            let o = lean_alloc_string(2, 2, 1);
            lean_string_wcstr(o)
                .cast::<u8>()
                .copy_from_nonoverlapping(b"a\0".as_ptr(), 2);
            o
        });
        string_mark_no_text(no_text);
        assert!(string_mark_a_files(own) && string_is_marked_a_files(own));
        assert!(string_may_be_a_files(own) && !string_may_be_a_files(other));
        assert_eq!(lean_sharecommon_eq(own, other), 1);
        assert_eq!(lean_sharecommon_eq(own, no_text), 0);
        assert_eq!(lean_sharecommon_hash(own), lean_sharecommon_hash(other));
        lean_inc(own);
        lean_inc(other);
        let two = ctor(0, &[own, other], &[]);
        let r = lean_sharecommon_quick(two);
        assert_eq!(
            [field(r, 0), field(r, 1)],
            [own; 2],
            "the first one is both"
        );
        for (of, marks) in [
            (own, [true, false]),
            (other, [false, false]),
            (no_text, [false, true]),
        ] {
            let copy = lean_alloc_string(2, 2, 1);
            string_marks_go_along(of, copy);
            let has = [string_is_marked_a_files(copy), string_may_be_no_text(copy)];
            assert_eq!(has, marks);
            lean_free_object(copy);
        }
        // (one that's never freed may lie where nobody can write)
        lean_mark_persistent(other);
        assert!(!string_mark_a_files(other) && !string_is_marked_a_files(other));
        for o in [r, two, own, no_text] {
            lean_dec(o);
        }
    }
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

/// spec 016 FR18: what slean keeps behind an object's fields is no part of it. The object is equal to one without it, and its
/// copy has the scalar bytes right behind the fields that are left, whoever of the two was met first.
#[test]
fn what_is_kept_behind_the_fields_is_left_out_of_the_copy() {
    // SAFETY: objects built and owned here; `lean_sharecommon_quick` borrows its argument. The class's values are never freed.
    unsafe {
        let class = lean_register_external_class(None, None);
        slean_rt_core::object::keep_behind(class);
        let bytes = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        let own = || [lean_box(7), lean_mk_string(c"a".as_ptr())];
        let plain = || ctor(1, &own(), &bytes);
        let longer = || {
            let [a, b] = own();
            let behind = lean_alloc_external(class, core::ptr::null_mut());
            ctor(1, &[a, b, behind], &bytes)
        };
        for (first, second) in [
            (plain(), longer()),
            (longer(), plain()),
            (longer(), longer()),
        ] {
            let root = ctor(0, &[first, second], &[]);
            let r = lean_sharecommon_quick(root);
            let one = field(r, 0);
            assert_eq!(one, field(r, 1), "they are equal");
            assert_eq!(lean_ctor_num_objs(one), 2);
            assert_eq!(lean_object_byte_size(one), 8 + 2 * 8 + bytes.len());
            let its = core::slice::from_raw_parts((one as *const u8).add(8 + 2 * 8), bytes.len());
            assert_eq!(its, bytes);
            lean_dec(r);
            lean_dec(root);
        }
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

/// spec 010 FR74: an object a million levels deep, twice in its parent, is shared on a thread with a
/// stack of 64 KiB; an array between two levels, a big array and an empty one keep their elements in
/// order.
#[test]
fn a_deep_object_is_shared_on_a_small_stack() {
    fn deep(levels: usize) -> *mut lean_object {
        // SAFETY: fresh objects, each owned by the next.
        unsafe {
            let mut o = lean_box(0);
            for i in 0..levels {
                o = ctor(1, &[lean_box(i % 3), o], &[]);
                if i % 1000 == 0 {
                    let a = lean_mk_empty_array();
                    o = lean_array_push(lean_array_push(a, lean_box(i)), o);
                }
            }
            o
        }
    }
    let run = || {
        // SAFETY: as above; the argument is borrowed.
        unsafe {
            let mut big = lean_mk_empty_array();
            for i in 0..10_000 {
                big = lean_array_push(big, ctor(2, &[lean_box(i / 2)], &[]));
            }
            let empty = lean_mk_empty_array();
            let root = ctor(
                0,
                &[deep(1_000_000), deep(1_000_000), big, empty],
                &[1, 2, 3],
            );
            let r = lean_sharecommon_quick(root);
            assert_eq!(field(r, 0), field(r, 1));
            let mut levels = 0;
            let mut o = field(r, 0);
            while !lean_is_scalar(o) {
                if lean_ptr_tag(o) == LeanArray {
                    assert_eq!(lean_array_size(o), 2);
                    assert_eq!(lean_array_get_core(o, 0), lean_box(999_999 - levels));
                    o = lean_array_get_core(o, 1);
                } else {
                    assert_eq!(field(o, 0), lean_box((999_999 - levels) % 3));
                    o = field(o, 1);
                    levels += 1;
                }
            }
            assert_eq!(levels, 1_000_000);
            let big = field(r, 2);
            assert_eq!(lean_array_size(big), 10_000);
            for i in 0..10_000 {
                let e = lean_array_get_core(big, i);
                assert_eq!(e, lean_array_get_core(big, i / 2 * 2));
                assert_eq!(field(e, 0), lean_box(i / 2));
            }
            assert_eq!(lean_array_size(field(r, 3)), 0);
            assert_eq!(*(r as *const u8).add(8 + 8 * 4 + 2), 3);
            lean_dec(r);
            lean_dec(root);
        }
    };
    let small = std::thread::Builder::new().stack_size(64 * 1024);
    small.spawn(run).unwrap().join().unwrap();
}
