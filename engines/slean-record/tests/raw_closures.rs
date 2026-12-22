//! The raw recording API's state diffs (`diff_fp`) on hand-built objects with closures.

use slean_record::{diff_fp, entry_fp};

/// A constructor object with object `fields` (layout of lean.h v4.36).
fn ctor(tag: u8, fields: &[*const u8]) -> Box<[u64]> {
    let mut b = vec![0u64; 1 + fields.len()].into_boxed_slice();
    b[0] = 1
        | ((8 + 8 * fields.len() as u64) << 32)
        | ((fields.len() as u64) << 48)
        | ((tag as u64) << 56);
    for (i, f) in fields.iter().enumerate() {
        b[1 + i] = *f as u64;
    }
    b
}

/// A closure object (`lean_closure_object`): function at 8, arity and fixed count at 16 and 18,
/// fixed arguments from 24.
fn closure(fun: u64, fixed: &[*const u8]) -> Box<[u64]> {
    let mut b = vec![0u64; 3 + fixed.len()].into_boxed_slice();
    b[0] = 1 | (245u64 << 56);
    b[1] = fun;
    b[2] = 2 | ((fixed.len() as u64) << 16);
    for (i, f) in fixed.iter().enumerate() {
        b[3 + i] = *f as u64;
    }
    b
}

fn ptr(b: &[u64]) -> *const u8 {
    b.as_ptr() as *const u8
}

fn boxed(n: usize) -> *const u8 {
    (n << 1 | 1) as *const u8
}

/// spec 031 FR89: closures compare by function and captured arguments, in states (an attribute's
/// rebuilt handler table is no change) and in entries.
#[test]
fn state_diffs_compare_closures_by_contents() {
    let (c1, c2, c3) = (
        closure(0x1000, &[boxed(1)]),
        closure(0x1000, &[boxed(1)]),
        closure(0x1000, &[boxed(2)]),
    );
    let before = ctor(0, &[ptr(&c1), boxed(5)]);
    let rebuilt = ctor(0, &[ptr(&c2), boxed(5)]);
    let changed = ctor(0, &[ptr(&c3), boxed(5)]);
    // SAFETY: the buffers are valid objects for the walks.
    unsafe {
        assert_eq!(diff_fp(ptr(&rebuilt), ptr(&before)), Some(None));
        assert!(matches!(
            diff_fp(ptr(&changed), ptr(&before)),
            Some(Some(_))
        ));
        // Entries too (an attribute's entry holds its handler): equal closures, equal
        // fingerprints; another capture, another.
        assert!(entry_fp(ptr(&c1)).is_some());
        assert_eq!(entry_fp(ptr(&c1)), entry_fp(ptr(&c2)));
        assert_ne!(entry_fp(ptr(&c1)), entry_fp(ptr(&c3)));
    }
}
