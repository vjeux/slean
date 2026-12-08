//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/AC/Seq.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): operations on the AC solver's variable sequences
//! (`Lean.Grind.AC.Seq`): length, reversal, comparison, prefix/subsequence/subset tests,
//! superposition, and membership queries.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use crate::entry::{boxed_obj, boxed_u8};
use lean_calls::init::grind::ac::{concat, inst_b_eq_seq_beq};
use lean_obj::Nat;
use lean_obj::ffi::{borrow, from_raw, into_raw};
use lean_types::containers::ListView;
use lean_types::init::grind::ac::{Seq, SeqView};
use lean_types::lean::meta::tactic::grind::ac::seq::{SubseqResult, SubsetResult};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_leanobj::compiled::O;
use slean_leanobj::statics::{StaticClosure, SyncPtr};
use slean_rt::lean::*;
use std::cmp::Ordering;
use std::ffi::c_void;

const MODULE: &str = "Lean.Meta.Tactic.Grind.AC.Seq";

unsafe extern "C" {
    // `Init.Grind.AC` (stays Lean): `instAppendSeq`'s function.
    fn l_Lean_Grind_AC_Seq_concat(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
}

// The module's private globals (`instInhabitedStartsWithResult`, `a`), which compiled code reads by
// name: defined here and set by the port's initializer, as Lean's initializer sets them.
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_instInhabitedStartsWithResult:
    *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_a: *mut lean_object =
    std::ptr::null_mut();

/// `Seq.length`.
pub fn length(mut s: &Seq) -> Nat {
    let mut n = 1usize;
    while let SeqView::Cons { s: rest, .. } = s.view() {
        n += 1;
        s = rest;
    }
    Nat::small(n)
}

/// `Seq.isVar`.
pub fn is_var(s: &Seq) -> bool {
    matches!(s.view(), SeqView::Var { .. })
}

/// `Seq.reverse`.
pub fn reverse(s: &Seq) -> Seq {
    match s.view() {
        SeqView::Var { .. } => s.clone(),
        SeqView::Cons { x, s: rest } => reverse_go(rest, Seq::var(x.clone())),
    }
}

/// `Seq.reverse.go s acc`.
fn reverse_go(mut s: &Seq, mut acc: Seq) -> Seq {
    loop {
        match s.view() {
            SeqView::Var { x } => return Seq::cons(x.clone(), acc),
            SeqView::Cons { x, s: rest } => {
                acc = Seq::cons(x.clone(), acc);
                s = rest;
            }
        }
    }
}

/// The number of variables of `s`.
fn len(mut s: &Seq) -> usize {
    let mut n = 1;
    while let SeqView::Cons { s: rest, .. } = s.view() {
        n += 1;
        s = rest;
    }
    n
}

/// `Seq.compare s₁ s₂`: shorter first, then lexicographic.
pub fn compare(s1: &Seq, s2: &Seq) -> Ordering {
    match len(s1).cmp(&len(s2)) {
        Ordering::Equal => compare_lex(s1, s2),
        o => o,
    }
}

/// `Seq.compare.lex s₁ s₂`.
fn compare_lex(mut s1: &Seq, mut s2: &Seq) -> Ordering {
    loop {
        match (s1.view(), s2.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => return x.cmp(y),
            (SeqView::Cons { .. }, SeqView::Var { .. }) => return Ordering::Greater,
            (SeqView::Var { .. }, SeqView::Cons { .. }) => return Ordering::Less,
            (SeqView::Cons { x, s: r1 }, SeqView::Cons { x: y, s: r2 }) => match x.cmp(y) {
                Ordering::Equal => (s1, s2) = (r1, r2),
                o => return o,
            },
        }
    }
}

/// `StartsWithResult` (private).
enum StartsWith {
    False,
    Exact,
    Prefix(Seq),
}

/// `s₁.startsWith s₂`: whether `s₁` begins with `s₂`.
fn starts_with(mut s1: &Seq, mut s2: &Seq) -> StartsWith {
    loop {
        match (s2.view(), s1.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => {
                return if x == y {
                    StartsWith::Exact
                } else {
                    StartsWith::False
                };
            }
            (SeqView::Var { x }, SeqView::Cons { x: y, s }) => {
                return if x == y {
                    StartsWith::Prefix(s.clone())
                } else {
                    StartsWith::False
                };
            }
            (SeqView::Cons { .. }, SeqView::Var { .. }) => return StartsWith::False,
            (SeqView::Cons { x, s: r2 }, SeqView::Cons { x: y, s: r1 }) => {
                if x != y {
                    return StartsWith::False;
                }
                (s1, s2) = (r1, r2);
            }
        }
    }
}

/// `s₁.subseq s₂`: whether `s₁` is a subsequence of `s₂`, and how.
pub fn subseq(s1: &Seq, s2: &Seq) -> SubseqResult {
    match s2.view() {
        SeqView::Var { .. } => {
            if inst_b_eq_seq_beq(s1, s2) {
                SubseqResult::exact()
            } else {
                SubseqResult::r#false()
            }
        }
        SeqView::Cons { x, s } => match starts_with(s2, s1) {
            StartsWith::False => subseq_go(s1, s, Seq::var(x.clone())),
            StartsWith::Exact => SubseqResult::exact(),
            StartsWith::Prefix(s) => SubseqResult::prefix(s),
        },
    }
}

/// `Seq.subseq.go s₁ s₂ acc`.
fn subseq_go(s1: &Seq, mut s2: &Seq, mut acc: Seq) -> SubseqResult {
    loop {
        match s2.view() {
            SeqView::Var { .. } => {
                return if inst_b_eq_seq_beq(s1, s2) {
                    SubseqResult::suffix(reverse(&acc))
                } else {
                    SubseqResult::r#false()
                };
            }
            SeqView::Cons { x, s } => match starts_with(s2, s1) {
                StartsWith::False => {
                    acc = Seq::cons(x.clone(), acc);
                    s2 = s;
                }
                StartsWith::Exact => return SubseqResult::suffix(reverse(&acc)),
                StartsWith::Prefix(s) => return SubseqResult::middle(reverse(&acc), s),
            },
        }
    }
}

/// `s₁.subset s₂`: whether `s₁` is a subset of `s₂`, both sorted, and the rest.
pub fn subset(mut s1: &Seq, mut s2: &Seq) -> SubsetResult {
    loop {
        match (s1.view(), s2.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => {
                return if x == y {
                    SubsetResult::exact()
                } else {
                    SubsetResult::r#false()
                };
            }
            (SeqView::Var { x }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    return SubsetResult::strict(r2.clone());
                } else if x < y {
                    return SubsetResult::r#false();
                } else {
                    return subset_go(s1, r2, Seq::var(y.clone()));
                }
            }
            (SeqView::Cons { .. }, SeqView::Var { .. }) => return SubsetResult::r#false(),
            (SeqView::Cons { x, s: r1 }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    (s1, s2) = (r1, r2);
                } else if x < y {
                    return SubsetResult::r#false();
                } else {
                    return subset_go(s1, r2, Seq::var(y.clone()));
                }
            }
        }
    }
}

/// `Seq.subset.go s₁ s₂ acc`.
fn subset_go(mut s1: &Seq, mut s2: &Seq, mut acc: Seq) -> SubsetResult {
    loop {
        match (s1.view(), s2.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => {
                return if x == y {
                    SubsetResult::strict(reverse(&acc))
                } else {
                    SubsetResult::r#false()
                };
            }
            (SeqView::Var { x }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    return SubsetResult::strict(concat(reverse(&acc), r2.clone()));
                } else if x < y {
                    return SubsetResult::r#false();
                }
                acc = Seq::cons(y.clone(), acc);
                s2 = r2;
            }
            (SeqView::Cons { .. }, SeqView::Var { .. }) => return SubsetResult::r#false(),
            (SeqView::Cons { x, s: r1 }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    (s1, s2) = (r1, r2);
                } else if x < y {
                    return SubsetResult::r#false();
                } else {
                    acc = Seq::cons(y.clone(), acc);
                    s2 = r2;
                }
            }
        }
    }
}

/// `Seq.isSorted`.
pub fn is_sorted(s: &Seq) -> bool {
    let SeqView::Cons { x, s } = s.view() else {
        return true;
    };
    let (mut x, mut s) = (x, s);
    loop {
        match s.view() {
            SeqView::Var { x: y } => return x <= y,
            SeqView::Cons { x: y, s: rest } => {
                if x > y {
                    return false;
                }
                (x, s) = (y, rest);
            }
        }
    }
}

/// `Seq.contains s x`.
pub fn contains(mut s: &Seq, x: &Nat) -> bool {
    loop {
        match s.view() {
            SeqView::Var { x: y } => return x == y,
            SeqView::Cons { x: y, s: rest } => {
                if x == y {
                    return true;
                }
                s = rest;
            }
        }
    }
}

/// `Seq.noAdjacentDuplicates`.
pub fn no_adjacent_duplicates(s: &Seq) -> bool {
    let SeqView::Cons { x, s } = s.view() else {
        return true;
    };
    let (mut x, mut s) = (x, s);
    loop {
        match s.view() {
            SeqView::Var { x: y } => return x != y,
            SeqView::Cons { x: y, s: rest } => {
                if x == y {
                    return false;
                }
                (x, s) = (y, rest);
            }
        }
    }
}

/// `s₁.sharesVar s₂`: a variable in common, both sorted.
pub fn shares_var(mut s1: &Seq, mut s2: &Seq) -> bool {
    loop {
        match (s1.view(), s2.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => return x == y,
            (SeqView::Var { x }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    return true;
                }
                s2 = r2;
            }
            (SeqView::Cons { x, s: r1 }, SeqView::Var { x: y }) => {
                if x == y {
                    return true;
                }
                s1 = r1;
            }
            (SeqView::Cons { x, s: r1 }, SeqView::Cons { x: y, s: r2 }) => {
                if x == y {
                    return true;
                } else if x < y {
                    s1 = r1;
                } else {
                    s2 = r2;
                }
            }
        }
    }
}

/// `toSeq? xs`.
pub fn to_seq(xs: &List<Nat>) -> Option<Seq> {
    let ListView::Cons { head, tail } = xs.view() else {
        return None;
    };
    let mut acc = Seq::var(head.clone());
    let mut xs = tail;
    while let ListView::Cons { head, tail } = xs.view() {
        acc = Seq::cons(head.clone(), acc);
        xs = tail;
    }
    Some(reverse(&acc))
}

/// `push s? x` (private).
fn push(s: Option<Seq>, x: &Nat) -> Option<Seq> {
    Some(match s {
        None => Seq::var(x.clone()),
        Some(s) => Seq::cons(x.clone(), s),
    })
}

/// `rev s?` (private).
fn rev(s: Option<Seq>) -> Option<Seq> {
    s.map(|s| reverse(&s))
}

/// `app s? s'` (private).
fn app(s: Option<Seq>, s2: Seq) -> Option<Seq> {
    Some(match s {
        None => s2,
        Some(s) => concat(s, s2),
    })
}

type Triple = Prod<Seq, Prod<Seq, Seq>>;

/// `(a, b, c)`.
fn triple(a: Seq, b: Seq, c: Seq) -> Triple {
    Prod::new(a, Prod::new(b, c))
}

/// `Seq.superposeAC?.mkResult r₁ c r₂`.
fn mk_result(r1: Option<Seq>, c: Option<Seq>, r2: Option<Seq>) -> Option<Triple> {
    Some(triple(r1?, c?, r2?))
}

/// `s₁.superposeAC? s₂`: `some (r₁, c, r₂)` with `s₁ == r₁.union c` and `s₂ == r₂.union c`.
pub fn superpose_ac(s1: &Seq, s2: &Seq) -> Option<Triple> {
    let (mut s1, mut s2) = (s1.clone(), s2.clone());
    let (mut r1, mut c, mut r2) = (None, None, None);
    loop {
        let (n1, n2) = match (s1.view(), s2.view()) {
            (SeqView::Var { x }, SeqView::Var { x: y }) => {
                return if x == y {
                    mk_result(rev(r1), rev(push(c, x)), rev(r2))
                } else {
                    mk_result(rev(push(r1, x)), rev(c), rev(push(r2, y)))
                };
            }
            (SeqView::Var { x }, SeqView::Cons { x: y, s: rest2 }) => {
                if x == y {
                    return mk_result(rev(r1), rev(push(c, x)), app(rev(r2), rest2.clone()));
                } else if x < y {
                    return mk_result(rev(push(r1, x)), rev(c), app(rev(r2), s2.clone()));
                }
                r2 = push(r2, y);
                (s1.clone(), rest2.clone())
            }
            (SeqView::Cons { x, s: rest1 }, SeqView::Var { x: y }) => {
                if x == y {
                    return mk_result(app(rev(r1), rest1.clone()), rev(push(c, x)), rev(r2));
                } else if x > y {
                    return mk_result(app(rev(r1), s1.clone()), rev(c), rev(push(r2, y)));
                }
                r1 = push(r1, x);
                (rest1.clone(), s2.clone())
            }
            (SeqView::Cons { x, s: rest1 }, SeqView::Cons { x: y, s: rest2 }) => {
                if x == y {
                    c = push(c, x);
                    (rest1.clone(), rest2.clone())
                } else if x < y {
                    r1 = push(r1, x);
                    (rest1.clone(), s2.clone())
                } else {
                    r2 = push(r2, y);
                    (s1.clone(), rest2.clone())
                }
            }
        };
        (s1, s2) = (n1, n2);
    }
}

/// `s₁.superpose? s₂`: `some (p, c, s)` with `s₁ == p ++ c` and `s₂ == c ++ s`.
pub fn superpose(s1: &Seq, s2: &Seq) -> Option<Triple> {
    let SeqView::Cons { x, s: rest } = s1.view() else {
        return None;
    };
    let mut p = Seq::var(x.clone());
    let mut s1 = rest;
    loop {
        match starts_with(s2, s1) {
            StartsWith::False => match s1.view() {
                SeqView::Var { .. } => return None,
                SeqView::Cons { x, s: rest } => {
                    p = Seq::cons(x.clone(), p);
                    s1 = rest;
                }
            },
            StartsWith::Exact => return None,
            StartsWith::Prefix(s) => return Some(triple(reverse(&p), s1.clone(), s)),
        }
    }
}

/// `Seq.firstVar`.
pub fn first_var(s: &Seq) -> &Nat {
    match s.view() {
        SeqView::Var { x } | SeqView::Cons { x, .. } => x,
    }
}

/// `Seq.lastVar`.
pub fn last_var(mut s: &Seq) -> &Nat {
    loop {
        match s.view() {
            SeqView::Var { x } => return x,
            SeqView::Cons { s: rest, .. } => s = rest,
        }
    }
}

/// `Ordering` as compiled code passes it: `lt`, `eq`, `gt` = 0, 1, 2.
fn ordering(o: Ordering) -> u8 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.length",
    fn l_Lean_Grind_AC_Seq_length(s: O) -> O, owned [], into_raw(length(borrow(&s))));
boxed_obj!(l_Lean_Grind_AC_Seq_length___boxed, l_Lean_Grind_AC_Seq_length, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.isVar",
    fn l_Lean_Grind_AC_Seq_isVar(s: O) -> u8, owned [], u8::from(is_var(borrow(&s))));
boxed_u8!(l_Lean_Grind_AC_Seq_isVar___boxed, l_Lean_Grind_AC_Seq_isVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.reverse",
    fn l_Lean_Grind_AC_Seq_reverse(s: O) -> O, owned [s], into_raw(reverse(&from_raw(s))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.compare",
    fn l_Lean_Grind_AC_Seq_compare(s1: O, s2: O) -> u8, owned [],
    ordering(compare(borrow(&s1), borrow(&s2))));
boxed_u8!(l_Lean_Grind_AC_Seq_compare___boxed, l_Lean_Grind_AC_Seq_compare, (s1, s2), dec: [s2, s1]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.instOfNatSeq_lean",
    fn l_Lean_Grind_AC_instOfNatSeq__lean(n: O) -> O, owned [n], into_raw(Seq::var(from_raw(n))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.subseq",
    fn l_Lean_Grind_AC_Seq_subseq(s1: O, s2: O) -> O, owned [s1, s2],
    into_raw(subseq(&from_raw(s1), &from_raw(s2))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.subset",
    fn l_Lean_Grind_AC_Seq_subset(s1: O, s2: O) -> O, owned [s1, s2],
    into_raw(subset(&from_raw(s1), &from_raw(s2))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.isSorted",
    fn l_Lean_Grind_AC_Seq_isSorted(s: O) -> u8, owned [], u8::from(is_sorted(borrow(&s))));
boxed_u8!(l_Lean_Grind_AC_Seq_isSorted___boxed, l_Lean_Grind_AC_Seq_isSorted, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.contains",
    fn l_Lean_Grind_AC_Seq_contains(s: O, x: O) -> u8, owned [],
    u8::from(contains(borrow(&s), borrow(&x))));
boxed_u8!(l_Lean_Grind_AC_Seq_contains___boxed, l_Lean_Grind_AC_Seq_contains, (s, x), dec: [x, s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.noAdjacentDuplicates",
    fn l_Lean_Grind_AC_Seq_noAdjacentDuplicates(s: O) -> u8, owned [],
    u8::from(no_adjacent_duplicates(borrow(&s))));
boxed_u8!(
    l_Lean_Grind_AC_Seq_noAdjacentDuplicates___boxed,
    l_Lean_Grind_AC_Seq_noAdjacentDuplicates,
    (s),
    dec: [s]
);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.sharesVar",
    fn l_Lean_Grind_AC_Seq_sharesVar(s1: O, s2: O) -> u8, owned [],
    u8::from(shares_var(borrow(&s1), borrow(&s2))));
boxed_u8!(l_Lean_Grind_AC_Seq_sharesVar___boxed, l_Lean_Grind_AC_Seq_sharesVar, (s1, s2), dec: [s2, s1]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.toSeq?",
    fn l_Lean_Grind_AC_toSeq_x3f(xs: O) -> O, owned [xs],
    into_raw(LOption::from_option(to_seq(&from_raw(xs)))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.superposeAC?",
    fn l_Lean_Grind_AC_Seq_superposeAC_x3f(s1: O, s2: O) -> O, owned [s1, s2],
    into_raw(LOption::from_option(superpose_ac(&from_raw(s1), &from_raw(s2)))));
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.superpose?",
    fn l_Lean_Grind_AC_Seq_superpose_x3f(s1: O, s2: O) -> O, owned [s1],
    into_raw(LOption::from_option(superpose(&from_raw(s1), borrow(&s2)))));
boxed_obj!(l_Lean_Grind_AC_Seq_superpose_x3f___boxed, l_Lean_Grind_AC_Seq_superpose_x3f, (s1, s2), dec: [s2]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.firstVar",
    fn l_Lean_Grind_AC_Seq_firstVar(s: O) -> O, owned [],
    into_raw(first_var(borrow::<Seq>(&s)).clone()));
boxed_obj!(l_Lean_Grind_AC_Seq_firstVar___boxed, l_Lean_Grind_AC_Seq_firstVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.startsWithVar",
    fn l_Lean_Grind_AC_Seq_startsWithVar(s: O, x: O) -> u8, owned [],
    u8::from(borrow::<Nat>(&x) == first_var(borrow(&s))));
boxed_u8!(l_Lean_Grind_AC_Seq_startsWithVar___boxed, l_Lean_Grind_AC_Seq_startsWithVar, (s, x), dec: [x, s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.lastVar",
    fn l_Lean_Grind_AC_Seq_lastVar(s: O) -> O, owned [],
    into_raw(last_var(borrow::<Seq>(&s)).clone()));
boxed_obj!(l_Lean_Grind_AC_Seq_lastVar___boxed, l_Lean_Grind_AC_Seq_lastVar, (s), dec: [s]);
slean_leanobj::entry!(MODULE, "Lean.Grind.AC.Seq.endsWithVar",
    fn l_Lean_Grind_AC_Seq_endsWithVar(s: O, x: O) -> u8, owned [],
    u8::from(borrow::<Nat>(&x) == last_var(borrow(&s))));
boxed_u8!(l_Lean_Grind_AC_Seq_endsWithVar___boxed, l_Lean_Grind_AC_Seq_endsWithVar, (s, x), dec: [x, s]);

// The compiler-made eliminators of `SubseqResult` and `SubsetResult` (fields per constructor).
slean_leanobj::ctor_elims! {
    fields: [0, 0, 1, 1, 2];
    ctor_idx: l_Lean_Grind_AC_SubseqResult_ctorIdx___impl, l_Lean_Grind_AC_SubseqResult_ctorIdx___impl___boxed;
    ctor_elim: l_Lean_Grind_AC_SubseqResult_ctorElim___redArg, l_Lean_Grind_AC_SubseqResult_ctorElim, l_Lean_Grind_AC_SubseqResult_ctorElim___boxed;
    elims: [
        l_Lean_Grind_AC_SubseqResult_false_elim___redArg, l_Lean_Grind_AC_SubseqResult_false_elim;
        l_Lean_Grind_AC_SubseqResult_exact_elim___redArg, l_Lean_Grind_AC_SubseqResult_exact_elim;
        l_Lean_Grind_AC_SubseqResult_prefix_elim___redArg, l_Lean_Grind_AC_SubseqResult_prefix_elim;
        l_Lean_Grind_AC_SubseqResult_suffix_elim___redArg, l_Lean_Grind_AC_SubseqResult_suffix_elim;
        l_Lean_Grind_AC_SubseqResult_middle_elim___redArg, l_Lean_Grind_AC_SubseqResult_middle_elim;
    ];
}
slean_leanobj::ctor_elims! {
    fields: [0, 0, 1];
    ctor_idx: l_Lean_Grind_AC_SubsetResult_ctorIdx___impl, l_Lean_Grind_AC_SubsetResult_ctorIdx___impl___boxed;
    ctor_elim: l_Lean_Grind_AC_SubsetResult_ctorElim___redArg, l_Lean_Grind_AC_SubsetResult_ctorElim, l_Lean_Grind_AC_SubsetResult_ctorElim___boxed;
    elims: [
        l_Lean_Grind_AC_SubsetResult_false_elim___redArg, l_Lean_Grind_AC_SubsetResult_false_elim;
        l_Lean_Grind_AC_SubsetResult_exact_elim___redArg, l_Lean_Grind_AC_SubsetResult_exact_elim;
        l_Lean_Grind_AC_SubsetResult_strict_elim___redArg, l_Lean_Grind_AC_SubsetResult_strict_elim;
    ];
}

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
    globals: [
        l_Lean_Grind_AC_instInhabitedStartsWithResult_default,
        l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_instInhabitedStartsWithResult,
        l___private_Lean_Meta_Tactic_Grind_AC_Seq_0__Lean_Grind_AC_a,
    ];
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
        l_Lean_Grind_AC_SubseqResult_ctorIdx___impl as *const (),
        l_Lean_Grind_AC_SubseqResult_ctorIdx___impl___boxed as *const (),
        l_Lean_Grind_AC_SubseqResult_ctorElim___redArg as *const (),
        l_Lean_Grind_AC_SubseqResult_false_elim___redArg as *const (),
        l_Lean_Grind_AC_SubseqResult_exact_elim___redArg as *const (),
        l_Lean_Grind_AC_SubseqResult_prefix_elim___redArg as *const (),
        l_Lean_Grind_AC_SubseqResult_suffix_elim___redArg as *const (),
        l_Lean_Grind_AC_SubseqResult_middle_elim___redArg as *const (),
        l_Lean_Grind_AC_SubsetResult_ctorIdx___impl as *const (),
        l_Lean_Grind_AC_SubsetResult_ctorIdx___impl___boxed as *const (),
        l_Lean_Grind_AC_SubsetResult_ctorElim___redArg as *const (),
        l_Lean_Grind_AC_SubsetResult_false_elim___redArg as *const (),
        l_Lean_Grind_AC_SubsetResult_exact_elim___redArg as *const (),
        l_Lean_Grind_AC_SubsetResult_strict_elim___redArg as *const (),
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
