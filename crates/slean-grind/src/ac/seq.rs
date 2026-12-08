//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/Seq.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): operations on the AC solver's variable sequences
//! (`Lean.Grind.AC.Seq`): length, reversal, comparison, prefix/subsequence/subset tests,
//! superposition, and membership queries.
//!
//! Layouts: `Seq.var x` is constructor 0 (one field), `Seq.cons x s` 1 (two). The results:
//! `StartsWithResult` (private) is `false` (scalar 0), `exact` (scalar 1), `prefix s` (2);
//! `SubseqResult` adds `suffix s` (3) and `middle p s` (4); `SubsetResult` is `false`, `exact`,
//! `strict s` (2). `Option` is `none` (scalar 0) or `some v` (1), pairs constructor 0.
//!
//! Each function allocates and reuses cells where Lean's compiled module does: a cell is reused
//! only for a result with the same number of fields, possibly retagged.

use crate::entry::{boxed_obj, boxed_u8};
use slean_leanobj::compiled::O;
use slean_leanobj::compiled::{build, free, take, take_some};
use slean_leanobj::statics::{StaticClosure, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.AC.Seq";

const VAR: u32 = 0;
const CONS: u32 = 1;

unsafe extern "C" {
    // `Init.Grind.AC` (stays Lean).
    fn l_Lean_Grind_AC_Seq_concat(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Grind_AC_instBEqSeq_beq(a: *mut lean_object, b: *mut lean_object) -> u8;
    // The original's private globals, which its own code reads.
    static mut l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_instInhabitedStartsWithResult:
        *mut lean_object;
    static mut l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_a: *mut lean_object;
}

unsafe fn alloc1(tag: u32, a: *mut lean_object) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(o, 0, a);
        o
    }
}

unsafe fn alloc2(tag: u32, a: *mut lean_object, b: *mut lean_object) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(tag, 2, 0);
        lean_ctor_set(o, 0, a);
        lean_ctor_set(o, 1, b);
        o
    }
}

unsafe fn tag(o: *mut lean_object) -> u32 {
    unsafe { lean_obj_tag(o) }
}

unsafe fn field(o: *mut lean_object, i: u32) -> *mut lean_object {
    unsafe { lean_ctor_get(o, i) }
}

unsafe fn nat_eq(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_nat_dec_eq(a, b) != 0 }
}

unsafe fn nat_lt(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_nat_dec_lt(a, b) != 0 }
}

/// `Seq.length` (`s` borrowed).
unsafe fn length(mut s: *mut lean_object) -> *mut lean_object {
    unsafe {
        let mut n = 1usize;
        while tag(s) == CONS {
            n += 1;
            s = field(s, 1);
        }
        lean_usize_to_nat(n)
    }
}

/// `Seq.reverse.go s acc`: both owned; each `cons` cell is reused for the accumulator.
unsafe fn reverse_go(mut s: *mut lean_object, mut acc: *mut lean_object) -> *mut lean_object {
    unsafe {
        loop {
            let x = field(s, 0);
            if tag(s) == VAR {
                lean_inc(x);
                lean_dec_ref(s);
                return alloc2(CONS, x, acc);
            }
            let tail = field(s, 1);
            let cell = take::<2>(s).0;
            acc = build(cell, CONS, &[x, acc]);
            s = tail;
        }
    }
}

/// `Seq.reverse` (`s` owned).
unsafe fn reverse(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        if tag(s) == VAR {
            return s;
        }
        let x = field(s, 0);
        lean_inc(x);
        let tail = field(s, 1);
        lean_inc_ref(tail);
        lean_dec_ref(s);
        reverse_go(tail, alloc1(VAR, x))
    }
}

/// `Ordering` as a `UInt8`: `lt`, `eq`, `gt`.
const LT: u8 = 0;
const EQ: u8 = 1;
const GT: u8 = 2;

unsafe fn compare_nat(x: *mut lean_object, y: *mut lean_object) -> u8 {
    unsafe {
        if nat_lt(x, y) {
            LT
        } else if nat_eq(x, y) {
            EQ
        } else {
            GT
        }
    }
}

/// `Seq.compare.lex` (both borrowed).
unsafe fn compare_lex(mut s1: *mut lean_object, mut s2: *mut lean_object) -> u8 {
    unsafe {
        loop {
            match (tag(s1), tag(s2)) {
                (VAR, VAR) => return compare_nat(field(s1, 0), field(s2, 0)),
                (VAR, _) => return LT,
                (_, VAR) => return GT,
                _ => match compare_nat(field(s1, 0), field(s2, 0)) {
                    EQ => {
                        s1 = field(s1, 1);
                        s2 = field(s2, 1);
                    }
                    o => return o,
                },
            }
        }
    }
}

/// `Seq.compare`: by length, then lexicographically (both borrowed).
unsafe fn compare(s1: *mut lean_object, s2: *mut lean_object) -> u8 {
    unsafe {
        let n1 = length(s1);
        let n2 = length(s2);
        let o = if nat_lt(n1, n2) {
            LT
        } else if nat_lt(n2, n1) {
            GT
        } else {
            compare_lex(s1, s2)
        };
        lean_dec(n1);
        lean_dec(n2);
        o
    }
}

/// `s₁.startsWith s₂`: `s₁` borrowed, `s₂` owned (its `var` cell becomes `prefix`).
unsafe fn starts_with(mut s1: *mut lean_object, mut s2: *mut lean_object) -> *mut lean_object {
    unsafe {
        loop {
            if tag(s2) == VAR {
                let x = field(s2, 0);
                if tag(s1) == VAR {
                    lean_inc(x);
                    lean_dec_ref(s2);
                    let eq = nat_eq(x, field(s1, 0));
                    lean_dec(x);
                    return lean_box(usize::from(eq));
                }
                let cell = take::<1>(s2).0;
                let eq = nat_eq(x, field(s1, 0));
                lean_dec(x);
                if !eq {
                    free(cell);
                    return lean_box(0);
                }
                let s = field(s1, 1);
                lean_inc_ref(s);
                return build(cell, 2, &[s]);
            }
            if tag(s1) == VAR {
                lean_dec_ref(s2);
                return lean_box(0);
            }
            let x = field(s2, 0);
            lean_inc(x);
            let tail2 = field(s2, 1);
            lean_inc_ref(tail2);
            lean_dec_ref(s2);
            let eq = nat_eq(x, field(s1, 0));
            lean_dec(x);
            if !eq {
                lean_dec_ref(tail2);
                return lean_box(0);
            }
            s1 = field(s1, 1);
            s2 = tail2;
        }
    }
}

/// `Seq.subseq.go s₁ s₂ acc`: all owned.
unsafe fn subseq_go(
    s1: *mut lean_object,
    mut s2: *mut lean_object,
    mut acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if tag(s2) == VAR {
                let eq = l_Lean_Grind_AC_instBEqSeq_beq(s1, s2) != 0;
                lean_dec_ref(s2);
                lean_dec_ref(s1);
                if !eq {
                    lean_dec_ref(acc);
                    return lean_box(0);
                }
                return alloc1(3, reverse(acc));
            }
            let x = field(s2, 0);
            lean_inc(x);
            let tail = field(s2, 1);
            lean_inc_ref(tail);
            lean_inc_ref(s1);
            let r = starts_with(s2, s1);
            let cell = take_some(s2, [false; 2]).0;
            match tag(r) {
                0 => {
                    acc = build(cell, CONS, &[x, acc]);
                    s2 = tail;
                }
                1 => {
                    free(cell);
                    lean_dec_ref(tail);
                    lean_dec(x);
                    lean_dec_ref(s1);
                    return alloc1(3, reverse(acc));
                }
                _ => {
                    free(cell);
                    lean_dec_ref(tail);
                    lean_dec(x);
                    lean_dec_ref(s1);
                    let s = field(r, 0);
                    lean_inc_ref(s);
                    lean_dec_ref(r);
                    return alloc2(4, reverse(acc), s);
                }
            }
        }
    }
}

/// `Seq.subseq s₁ s₂`: both owned.
unsafe fn subseq(s1: *mut lean_object, s2: *mut lean_object) -> *mut lean_object {
    unsafe {
        if tag(s2) == VAR {
            let eq = l_Lean_Grind_AC_instBEqSeq_beq(s1, s2) != 0;
            lean_dec_ref(s2);
            lean_dec_ref(s1);
            return lean_box(usize::from(eq));
        }
        let x = field(s2, 0);
        lean_inc(x);
        let tail = field(s2, 1);
        lean_inc_ref(tail);
        lean_inc_ref(s1);
        let r = starts_with(s2, s1);
        lean_dec_ref(s2);
        match tag(r) {
            0 => subseq_go(s1, tail, alloc1(VAR, x)),
            1 => {
                lean_dec_ref(tail);
                lean_dec(x);
                lean_dec_ref(s1);
                lean_box(1)
            }
            _ => {
                lean_dec_ref(tail);
                lean_dec(x);
                lean_dec_ref(s1);
                let s = field(r, 0);
                let cell = take::<1>(r).0;
                build(cell, 2, &[s])
            }
        }
    }
}

/// `Seq.subset.go s₁ s₂ acc`: all owned.
unsafe fn subset_go(
    mut s1: *mut lean_object,
    mut s2: *mut lean_object,
    mut acc: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            if tag(s1) == VAR {
                let x = field(s1, 0);
                if tag(s2) == VAR {
                    let cell = take::<1>(s1).0;
                    let y = field(s2, 0);
                    lean_inc(y);
                    lean_dec_ref(s2);
                    let eq = nat_eq(x, y);
                    lean_dec(y);
                    lean_dec(x);
                    if !eq {
                        free(cell);
                        lean_dec_ref(acc);
                        return lean_box(0);
                    }
                    return build(cell, 2, &[reverse(acc)]);
                }
                let y = field(s2, 0);
                let tail2 = field(s2, 1);
                let cell2 = take::<2>(s2).0;
                if !nat_eq(x, y) {
                    if !nat_lt(x, y) {
                        acc = build(cell2, CONS, &[y, acc]);
                        s2 = tail2;
                        continue;
                    }
                    free(cell2);
                    lean_dec_ref(tail2);
                    lean_dec(y);
                    lean_dec_ref(s1);
                    lean_dec_ref(acc);
                    return lean_box(0);
                }
                free(cell2);
                lean_dec(y);
                let cell1 = take_some(s1, [false; 1]).0;
                let s = l_Lean_Grind_AC_Seq_concat(reverse(acc), tail2);
                return build(cell1, 2, &[s]);
            }
            if tag(s2) == VAR {
                lean_dec_ref(s2);
                lean_dec_ref(s1);
                lean_dec_ref(acc);
                return lean_box(0);
            }
            let x = field(s1, 0);
            let tail1 = field(s1, 1);
            let y = field(s2, 0);
            let tail2 = field(s2, 1);
            let cell2 = take::<2>(s2).0;
            if !nat_eq(x, y) {
                if !nat_lt(x, y) {
                    acc = build(cell2, CONS, &[y, acc]);
                    s2 = tail2;
                    continue;
                }
                free(cell2);
                lean_dec_ref(tail2);
                lean_dec(y);
                lean_dec_ref(s1);
                lean_dec_ref(acc);
                return lean_box(0);
            }
            lean_inc_ref(tail1);
            free(cell2);
            lean_dec(y);
            lean_dec_ref(s1);
            s1 = tail1;
            s2 = tail2;
        }
    }
}

/// `Seq.subset s₁ s₂`: both owned (and sorted).
unsafe fn subset(mut s1: *mut lean_object, mut s2: *mut lean_object) -> *mut lean_object {
    unsafe {
        loop {
            if tag(s1) == VAR {
                let x = field(s1, 0);
                if tag(s2) == VAR {
                    lean_inc(x);
                    lean_dec_ref(s1);
                    let y = field(s2, 0);
                    lean_inc(y);
                    lean_dec_ref(s2);
                    let eq = nat_eq(x, y);
                    lean_dec(y);
                    lean_dec(x);
                    return lean_box(usize::from(eq));
                }
                let y = field(s2, 0);
                lean_inc(y);
                let tail2 = field(s2, 1);
                lean_inc_ref(tail2);
                lean_dec_ref(s2);
                if !nat_eq(x, y) {
                    if !nat_lt(x, y) {
                        return subset_go(s1, tail2, alloc1(VAR, y));
                    }
                    lean_dec_ref(tail2);
                    lean_dec(y);
                    lean_dec_ref(s1);
                    return lean_box(0);
                }
                lean_dec(y);
                let cell = take_some(s1, [false; 1]).0;
                return build(cell, 2, &[tail2]);
            }
            if tag(s2) == VAR {
                lean_dec_ref(s2);
                lean_dec_ref(s1);
                return lean_box(0);
            }
            let x = field(s1, 0);
            let tail1 = field(s1, 1);
            let y = field(s2, 0);
            lean_inc(y);
            let tail2 = field(s2, 1);
            lean_inc_ref(tail2);
            lean_dec_ref(s2);
            if !nat_eq(x, y) {
                if !nat_lt(x, y) {
                    return subset_go(s1, tail2, alloc1(VAR, y));
                }
                lean_dec_ref(tail2);
                lean_dec(y);
                lean_dec_ref(s1);
                return lean_box(0);
            }
            lean_inc_ref(tail1);
            lean_dec(y);
            lean_dec_ref(s1);
            s1 = tail1;
            s2 = tail2;
        }
    }
}

/// `Seq.isSorted` (borrowed).
unsafe fn is_sorted(s: *mut lean_object) -> bool {
    unsafe {
        if tag(s) == VAR {
            return true;
        }
        let mut x = field(s, 0);
        let mut s = field(s, 1);
        loop {
            let y = field(s, 0);
            if lean_nat_dec_le(x, y) == 0 {
                return false;
            }
            if tag(s) == VAR {
                return true;
            }
            x = y;
            s = field(s, 1);
        }
    }
}

/// `Seq.contains s x` (borrowed).
unsafe fn contains(mut s: *mut lean_object, x: *mut lean_object) -> bool {
    unsafe {
        loop {
            if nat_eq(x, field(s, 0)) {
                return true;
            }
            if tag(s) == VAR {
                return false;
            }
            s = field(s, 1);
        }
    }
}

/// `Seq.noAdjacentDuplicates` (borrowed).
unsafe fn no_adjacent_duplicates(s: *mut lean_object) -> bool {
    unsafe {
        if tag(s) == VAR {
            return true;
        }
        let mut x = field(s, 0);
        let mut s = field(s, 1);
        loop {
            let y = field(s, 0);
            if nat_eq(x, y) {
                return false;
            }
            if tag(s) == VAR {
                return true;
            }
            x = y;
            s = field(s, 1);
        }
    }
}

/// `Seq.sharesVar s₁ s₂` (borrowed, sorted).
unsafe fn shares_var(mut s1: *mut lean_object, mut s2: *mut lean_object) -> bool {
    unsafe {
        loop {
            let x = field(s1, 0);
            let y = field(s2, 0);
            if nat_eq(x, y) {
                return true;
            }
            match (tag(s1), tag(s2)) {
                (VAR, VAR) => return false,
                (VAR, _) => s2 = field(s2, 1),
                (_, VAR) => s1 = field(s1, 1),
                _ => {
                    if nat_lt(x, y) {
                        s1 = field(s1, 1);
                    } else {
                        s2 = field(s2, 1);
                    }
                }
            }
        }
    }
}

/// `toSeq?.go xs acc`: both owned; each list cell is reused as a `cons`.
unsafe fn to_seq_go(mut xs: *mut lean_object, mut acc: *mut lean_object) -> *mut lean_object {
    unsafe {
        loop {
            if lean_is_scalar(xs) {
                return reverse(acc);
            }
            let head = field(xs, 0);
            let tail = field(xs, 1);
            let cell = take::<2>(xs).0;
            acc = build(cell, CONS, &[head, acc]);
            xs = tail;
        }
    }
}

/// `toSeq? xs` (owned).
unsafe fn to_seq(xs: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(xs) {
            return lean_box(0);
        }
        let head = field(xs, 0);
        lean_inc(head);
        let tail = field(xs, 1);
        lean_inc(tail);
        lean_dec_ref(xs);
        let s = to_seq_go(tail, alloc1(VAR, head));
        alloc1(1, s)
    }
}

/// `push s? x`: both owned.
unsafe fn push(s: *mut lean_object, x: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(s) {
            return alloc1(1, alloc1(VAR, x));
        }
        let v = field(s, 0);
        let cell = take::<1>(s).0;
        let c = alloc2(CONS, x, v);
        build(cell, 1, &[c])
    }
}

/// `rev s?`: owned.
unsafe fn rev(s: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(s) {
            return s;
        }
        let v = field(s, 0);
        let cell = take::<1>(s).0;
        build(cell, 1, &[reverse(v)])
    }
}

/// `app s? s'`: both owned.
unsafe fn app(s: *mut lean_object, s2: *mut lean_object) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(s) {
            return alloc1(1, s2);
        }
        let v = field(s, 0);
        let cell = take::<1>(s).0;
        build(cell, 1, &[l_Lean_Grind_AC_Seq_concat(v, s2)])
    }
}

/// `superposeAC?.mkResult r₁ c r₂`: `r₁`, `c` borrowed, `r₂` owned.
unsafe fn mk_result(
    r1: *mut lean_object,
    c: *mut lean_object,
    r2: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(r1) || lean_is_scalar(c) || lean_is_scalar(r2) {
            lean_dec(r2);
            return lean_box(0);
        }
        let v1 = field(r1, 0);
        let vc = field(c, 0);
        let v2 = field(r2, 0);
        let cell = take::<1>(r2).0;
        lean_inc(vc);
        let p2 = alloc2(0, vc, v2);
        lean_inc(v1);
        let p1 = alloc2(0, v1, p2);
        build(cell, 1, &[p1])
    }
}

/// `mkResult a b d` releasing `a` and `b`, as the compiled `go` does after each call.
unsafe fn finish(
    a: *mut lean_object,
    b: *mut lean_object,
    d: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = mk_result(a, b, d);
        lean_dec(b);
        lean_dec(a);
        r
    }
}

/// `superposeAC?.go s₁ s₂ r₁ c r₂`: all owned.
unsafe fn superpose_ac_go(
    mut s1: *mut lean_object,
    mut s2: *mut lean_object,
    mut r1: *mut lean_object,
    mut c: *mut lean_object,
    mut r2: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            let x = field(s1, 0);
            let y = field(s2, 0);
            match (tag(s1), tag(s2)) {
                (VAR, VAR) => {
                    lean_inc(x);
                    lean_dec_ref(s1);
                    lean_inc(y);
                    lean_dec_ref(s2);
                    if !nat_eq(x, y) {
                        let a = rev(push(r1, x));
                        let b = rev(c);
                        let d = rev(push(r2, y));
                        return finish(a, b, d);
                    }
                    lean_dec(y);
                    let a = rev(r1);
                    let b = rev(push(c, x));
                    let d = rev(r2);
                    return finish(a, b, d);
                }
                (VAR, _) => {
                    let tail2 = field(s2, 1);
                    if !nat_eq(x, y) {
                        if !nat_lt(x, y) {
                            lean_inc_ref(tail2);
                            lean_inc(y);
                            lean_dec_ref(s2);
                            r2 = push(r2, y);
                            s2 = tail2;
                            continue;
                        }
                        lean_inc(x);
                        lean_dec_ref(s1);
                        let a = rev(push(r1, x));
                        let b = rev(c);
                        let d = app(rev(r2), s2);
                        return finish(a, b, d);
                    }
                    lean_inc_ref(tail2);
                    lean_inc(x);
                    lean_dec_ref(s2);
                    lean_dec_ref(s1);
                    let a = rev(r1);
                    let b = rev(push(c, x));
                    let d = app(rev(r2), tail2);
                    return finish(a, b, d);
                }
                (_, VAR) => {
                    let tail1 = field(s1, 1);
                    if !nat_eq(x, y) {
                        if !nat_lt(x, y) {
                            lean_inc(y);
                            lean_dec_ref(s2);
                            let a = app(rev(r1), s1);
                            let b = rev(c);
                            let d = rev(push(r2, y));
                            return finish(a, b, d);
                        }
                        lean_inc_ref(tail1);
                        lean_inc(x);
                        lean_dec_ref(s1);
                        r1 = push(r1, x);
                        s1 = tail1;
                        continue;
                    }
                    lean_inc_ref(tail1);
                    lean_inc(x);
                    lean_dec_ref(s2);
                    lean_dec_ref(s1);
                    let a = app(rev(r1), tail1);
                    let b = rev(push(c, x));
                    let d = rev(r2);
                    return finish(a, b, d);
                }
                _ => {
                    let tail1 = field(s1, 1);
                    let tail2 = field(s2, 1);
                    if !nat_eq(x, y) {
                        if !nat_lt(x, y) {
                            lean_inc_ref(tail2);
                            lean_inc(y);
                            lean_dec_ref(s2);
                            r2 = push(r2, y);
                            s2 = tail2;
                        } else {
                            lean_inc_ref(tail1);
                            lean_inc(x);
                            lean_dec_ref(s1);
                            r1 = push(r1, x);
                            s1 = tail1;
                        }
                        continue;
                    }
                    lean_inc_ref(tail2);
                    lean_inc_ref(tail1);
                    lean_inc(x);
                    lean_dec_ref(s2);
                    lean_dec_ref(s1);
                    c = push(c, x);
                    s1 = tail1;
                    s2 = tail2;
                }
            }
        }
    }
}

/// `superpose?.go s₁ s₂ p`: `s₁`, `p` owned, `s₂` borrowed.
unsafe fn superpose_go(
    mut s1: *mut lean_object,
    s2: *mut lean_object,
    mut p: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        loop {
            lean_inc_ref(s1);
            let r = starts_with(s2, s1);
            match tag(r) {
                0 => {
                    if tag(s1) == VAR {
                        lean_dec_ref(s1);
                        lean_dec_ref(p);
                        return lean_box(0);
                    }
                    let x = field(s1, 0);
                    let tail = field(s1, 1);
                    let cell = take::<2>(s1).0;
                    p = build(cell, CONS, &[x, p]);
                    s1 = tail;
                }
                1 => {
                    lean_dec_ref(p);
                    lean_dec_ref(s1);
                    return lean_box(0);
                }
                _ => {
                    let s = field(r, 0);
                    let cell = take::<1>(r).0;
                    let pr = reverse(p);
                    let t = alloc2(0, s1, s);
                    let t = alloc2(0, pr, t);
                    return build(cell, 1, &[t]);
                }
            }
        }
    }
}

/// `Seq.superpose? s₁ s₂`: `s₁` owned, `s₂` borrowed.
unsafe fn superpose(s1: *mut lean_object, s2: *mut lean_object) -> *mut lean_object {
    unsafe {
        if tag(s1) == VAR {
            lean_dec_ref(s1);
            return lean_box(0);
        }
        let x = field(s1, 0);
        lean_inc(x);
        let tail = field(s1, 1);
        lean_inc_ref(tail);
        lean_dec_ref(s1);
        superpose_go(tail, s2, alloc1(VAR, x))
    }
}

/// `Seq.lastVar` (borrowed).
unsafe fn last_var(mut s: *mut lean_object) -> *mut lean_object {
    unsafe {
        while tag(s) == CONS {
            s = field(s, 1);
        }
        field(s, 0)
    }
}

slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.length", fn l_Lean_Grind_AC_Seq_length(s: O) -> O, owned [], length(s));
boxed_obj!(l_Lean_Grind_AC_Seq_length___boxed, l_Lean_Grind_AC_Seq_length, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.isVar", fn l_Lean_Grind_AC_Seq_isVar(s: O) -> u8, owned [], u8::from(tag(s) == VAR));
boxed_u8!(l_Lean_Grind_AC_Seq_isVar___boxed, l_Lean_Grind_AC_Seq_isVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.reverse", fn l_Lean_Grind_AC_Seq_reverse(s: O) -> O, owned [s], reverse(s));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.compare", fn l_Lean_Grind_AC_Seq_compare(s1: O, s2: O) -> u8, owned [], compare(s1, s2));
boxed_u8!(l_Lean_Grind_AC_Seq_compare___boxed, l_Lean_Grind_AC_Seq_compare, (s1, s2), dec: [s2, s1]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.instOfNatSeq_lean", fn l_Lean_Grind_AC_instOfNatSeq__lean(n: O) -> O, owned [n], alloc1(VAR, n));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.subseq", fn l_Lean_Grind_AC_Seq_subseq(s1: O, s2: O) -> O, owned [s1, s2], subseq(s1, s2));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.subset", fn l_Lean_Grind_AC_Seq_subset(s1: O, s2: O) -> O, owned [s1, s2], subset(s1, s2));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.isSorted", fn l_Lean_Grind_AC_Seq_isSorted(s: O) -> u8, owned [], u8::from(is_sorted(s)));
boxed_u8!(l_Lean_Grind_AC_Seq_isSorted___boxed, l_Lean_Grind_AC_Seq_isSorted, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.contains", fn l_Lean_Grind_AC_Seq_contains(s: O, x: O) -> u8, owned [], u8::from(contains(s, x)));
boxed_u8!(l_Lean_Grind_AC_Seq_contains___boxed, l_Lean_Grind_AC_Seq_contains, (s, x), dec: [x, s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.noAdjacentDuplicates", fn l_Lean_Grind_AC_Seq_noAdjacentDuplicates(s: O) -> u8, owned [], u8::from(no_adjacent_duplicates(s))
);
boxed_u8!(
    l_Lean_Grind_AC_Seq_noAdjacentDuplicates___boxed,
    l_Lean_Grind_AC_Seq_noAdjacentDuplicates,
    (s),
    dec: [s]
);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.sharesVar", fn l_Lean_Grind_AC_Seq_sharesVar(s1: O, s2: O) -> u8, owned [], u8::from(shares_var(s1, s2)));
boxed_u8!(l_Lean_Grind_AC_Seq_sharesVar___boxed, l_Lean_Grind_AC_Seq_sharesVar, (s1, s2), dec: [s2, s1]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.toSeq?", fn l_Lean_Grind_AC_toSeq_x3f(xs: O) -> O, owned [xs], to_seq(xs));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.superposeAC?", fn l_Lean_Grind_AC_Seq_superposeAC_x3f(s1: O, s2: O) -> O, owned [s1, s2], superpose_ac_go(s1, s2, lean_box(0), lean_box(0), lean_box(0))
);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.superpose?", fn l_Lean_Grind_AC_Seq_superpose_x3f(s1: O, s2: O) -> O, owned [s1], superpose(s1, s2));
boxed_obj!(l_Lean_Grind_AC_Seq_superpose_x3f___boxed, l_Lean_Grind_AC_Seq_superpose_x3f, (s1, s2), dec: [s2]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.firstVar", fn l_Lean_Grind_AC_Seq_firstVar(s: O) -> O, owned [], {
    let x = field(s, 0);
    lean_inc(x);
    x
});
boxed_obj!(l_Lean_Grind_AC_Seq_firstVar___boxed, l_Lean_Grind_AC_Seq_firstVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.startsWithVar", fn l_Lean_Grind_AC_Seq_startsWithVar(s: O, x: O) -> u8, owned [], u8::from(nat_eq(x, field(s, 0)))
);
boxed_u8!(l_Lean_Grind_AC_Seq_startsWithVar___boxed, l_Lean_Grind_AC_Seq_startsWithVar, (s, x), dec: [x, s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.lastVar", fn l_Lean_Grind_AC_Seq_lastVar(s: O) -> O, owned [], {
    let x = last_var(s);
    lean_inc(x);
    x
});
boxed_obj!(l_Lean_Grind_AC_Seq_lastVar___boxed, l_Lean_Grind_AC_Seq_lastVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.endsWithVar", fn l_Lean_Grind_AC_Seq_endsWithVar(s: O, x: O) -> u8, owned [], u8::from(nat_eq(x, last_var(s)))
);
boxed_u8!(l_Lean_Grind_AC_Seq_endsWithVar___boxed, l_Lean_Grind_AC_Seq_endsWithVar, (s, x), dec: [x, s]);

/// `SubseqResult.ctorElim` with the erased arguments removed: the fields of `t` (owned) passed to
/// `k` (owned), or `k` itself for a constructor without fields.
unsafe fn subseq_result_elim(t: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        match tag(t) {
            2 | 3 => {
                let s = field(t, 0);
                lean_inc_ref(s);
                lean_dec_ref(t);
                lean_apply_1(k, s)
            }
            4 => {
                let p = field(t, 0);
                lean_inc_ref(p);
                let s = field(t, 1);
                lean_inc_ref(s);
                lean_dec_ref(t);
                lean_apply_2(k, p, s)
            }
            _ => {
                lean_dec(t);
                k
            }
        }
    }
}

/// `SubsetResult.ctorElim` with the erased arguments removed (`t`, `k` owned).
unsafe fn subset_result_elim(t: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        if tag(t) == 2 {
            let s = field(t, 0);
            lean_inc_ref(s);
            lean_dec_ref(t);
            lean_apply_1(k, s)
        } else {
            lean_dec(t);
            k
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.ctorElim", fn l_Lean_Grind_AC_SubseqResult_ctorElim(motive: O, idx: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k)
);
boxed_obj!(
    l_Lean_Grind_AC_SubseqResult_ctorElim___boxed,
    l_Lean_Grind_AC_SubseqResult_ctorElim,
    (motive, idx, t, h, k),
    dec: [idx]
);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.false.elim", fn l_Lean_Grind_AC_SubseqResult_false_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.exact.elim", fn l_Lean_Grind_AC_SubseqResult_exact_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.prefix.elim", fn l_Lean_Grind_AC_SubseqResult_prefix_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.suffix.elim", fn l_Lean_Grind_AC_SubseqResult_suffix_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubseqResult.middle.elim", fn l_Lean_Grind_AC_SubseqResult_middle_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subseq_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubsetResult.ctorElim", fn l_Lean_Grind_AC_SubsetResult_ctorElim(motive: O, idx: O, t: O, h: O, k: O) -> O, owned [t, k], subset_result_elim(t, k)
);
boxed_obj!(
    l_Lean_Grind_AC_SubsetResult_ctorElim___boxed,
    l_Lean_Grind_AC_SubsetResult_ctorElim,
    (motive, idx, t, h, k),
    dec: [idx]
);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubsetResult.false.elim", fn l_Lean_Grind_AC_SubsetResult_false_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subset_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubsetResult.exact.elim", fn l_Lean_Grind_AC_SubsetResult_exact_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subset_result_elim(t, k));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.SubsetResult.strict.elim", fn l_Lean_Grind_AC_SubsetResult_strict_elim(motive: O, t: O, h: O, k: O) -> O, owned [t, k], subset_result_elim(t, k));

/// `instOrdSeq` and `instAppendSeq` (`compare := Seq.compare`, `append := Seq.concat`).
static ORD: StaticClosure =
    StaticClosure::new(l_Lean_Grind_AC_Seq_compare___boxed as *const c_void, 2);
static APPEND: StaticClosure = StaticClosure::new(l_Lean_Grind_AC_Seq_concat as *const c_void, 2);

#[unsafe(no_mangle)]
pub static mut l_Lean_Grind_AC_instOrdSeq__lean: SyncPtr = SyncPtr::of(&ORD);
#[unsafe(no_mangle)]
pub static mut l_Lean_Grind_AC_instAppendSeq__lean: SyncPtr = SyncPtr::of(&APPEND);

/// `instInhabitedStartsWithResult.default` (`.false`).
#[unsafe(no_mangle)]
pub static mut l_Lean_Grind_AC_instInhabitedStartsWithResult_default: *mut lean_object =
    std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Tactic_Grind_AC_Seq, meta_initialize_Lean_Meta_Tactic_Grind_AC_Seq, initialize_Lean_Meta_Tactic_Grind_AC_Seq;
    imports: [
        Init_Grind_AC: runtime_initialize_Init_Grind_AC, initialize_Init_Grind_AC,
        Init_Data_Ord: runtime_initialize_Init_Data_Ord, initialize_Init_Data_Ord,
        Init_Data_Nat_Internal_Linear: runtime_initialize_Init_Data_Nat_Internal_Linear, initialize_Init_Data_Nat_Internal_Linear,
    ];
    globals: [l_Lean_Grind_AC_instInhabitedStartsWithResult_default];
    aliases: [l_Lean_Grind_AC_instOrdSeq__lean, l_Lean_Grind_AC_instAppendSeq__lean];
    runtime: |_| {
        unsafe {
            l_Lean_Grind_AC_instInhabitedStartsWithResult_default = lean_box(0);
            l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_instInhabitedStartsWithResult =
                lean_box(0);
            l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_a = lean_unsigned_to_nat(1);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Grind_AC_Seq_length as *const (),
        l_Lean_Grind_AC_Seq_length___boxed as *const (),
        l_Lean_Grind_AC_Seq_isVar as *const (),
        l_Lean_Grind_AC_Seq_isVar___boxed as *const (),
        l_Lean_Grind_AC_Seq_reverse as *const (),
        l_Lean_Grind_AC_Seq_compare as *const (),
        l_Lean_Grind_AC_Seq_compare___boxed as *const (),
        l_Lean_Grind_AC_instOfNatSeq__lean as *const (),
        l_Lean_Grind_AC_Seq_subseq as *const (),
        l_Lean_Grind_AC_Seq_subset as *const (),
        l_Lean_Grind_AC_Seq_isSorted as *const (),
        l_Lean_Grind_AC_Seq_isSorted___boxed as *const (),
        l_Lean_Grind_AC_Seq_contains as *const (),
        l_Lean_Grind_AC_Seq_contains___boxed as *const (),
        l_Lean_Grind_AC_Seq_noAdjacentDuplicates as *const (),
        l_Lean_Grind_AC_Seq_noAdjacentDuplicates___boxed as *const (),
        l_Lean_Grind_AC_Seq_sharesVar as *const (),
        l_Lean_Grind_AC_Seq_sharesVar___boxed as *const (),
        l_Lean_Grind_AC_toSeq_x3f as *const (),
        l_Lean_Grind_AC_Seq_superposeAC_x3f as *const (),
        l_Lean_Grind_AC_Seq_superpose_x3f as *const (),
        l_Lean_Grind_AC_Seq_superpose_x3f___boxed as *const (),
        l_Lean_Grind_AC_Seq_firstVar as *const (),
        l_Lean_Grind_AC_Seq_firstVar___boxed as *const (),
        l_Lean_Grind_AC_Seq_startsWithVar as *const (),
        l_Lean_Grind_AC_Seq_startsWithVar___boxed as *const (),
        l_Lean_Grind_AC_Seq_lastVar as *const (),
        l_Lean_Grind_AC_Seq_lastVar___boxed as *const (),
        l_Lean_Grind_AC_Seq_endsWithVar as *const (),
        l_Lean_Grind_AC_Seq_endsWithVar___boxed as *const (),
        l_Lean_Grind_AC_SubseqResult_ctorElim as *const (),
        l_Lean_Grind_AC_SubseqResult_ctorElim___boxed as *const (),
        l_Lean_Grind_AC_SubseqResult_false_elim as *const (),
        l_Lean_Grind_AC_SubseqResult_exact_elim as *const (),
        l_Lean_Grind_AC_SubseqResult_prefix_elim as *const (),
        l_Lean_Grind_AC_SubseqResult_suffix_elim as *const (),
        l_Lean_Grind_AC_SubseqResult_middle_elim as *const (),
        l_Lean_Grind_AC_SubsetResult_ctorElim as *const (),
        l_Lean_Grind_AC_SubsetResult_ctorElim___boxed as *const (),
        l_Lean_Grind_AC_SubsetResult_false_elim as *const (),
        l_Lean_Grind_AC_SubsetResult_exact_elim as *const (),
        l_Lean_Grind_AC_SubsetResult_strict_elim as *const (),
        &raw const l_Lean_Grind_AC_instOrdSeq__lean as *const (),
        &raw const l_Lean_Grind_AC_instAppendSeq__lean as *const (),
        &raw const l_Lean_Grind_AC_instInhabitedStartsWithResult_default as *const (),
        runtime_initialize_Lean_Meta_Tactic_Grind_AC_Seq as *const (),
        meta_initialize_Lean_Meta_Tactic_Grind_AC_Seq as *const (),
        initialize_Lean_Meta_Tactic_Grind_AC_Seq as *const (),
    ]
}
