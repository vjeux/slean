//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/AC/Seq.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): operations on the AC solver's variable sequences
//! (`Lean.Grind.AC.Seq`): length, reversal, comparison, prefix/subsequence/subset tests,
//! superposition, and membership queries.
//!
//! On lean-types' handles (SAFETY.md); entries from
//! export!.

use lean_obj::Nat;
use lean_types::containers::ListView;
use lean_types::init::grind::ac::{Seq, SeqView};
use lean_types::lean::meta::tactic::grind::ac::seq::{SubseqResult, SubsetResult};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};
use slean_init::tactics::init::grind::ac::concat;
use std::cmp::Ordering;

/// `Seq.length`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.length", boxed)]
pub fn length(mut s: &Seq) -> Nat {
    let mut n = 1usize;
    while let SeqView::Cons { s: rest, .. } = s.view() {
        n += 1;
        s = rest;
    }
    Nat::small(n)
}

/// `Seq.isVar`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.isVar", boxed)]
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
            if ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<
                crate::data::derive_rt::Rt,
            >(s1, s2)
            {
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
                return if ::lean_types::init::grind::ac::lean_grind_ac_inst_beq_seq_beq::<
                    crate::data::derive_rt::Rt,
                >(s1, s2)
                {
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
#[lean_obj::lean_export("Lean.Grind.AC.Seq.isSorted", boxed)]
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
#[lean_obj::lean_export("Lean.Grind.AC.Seq.contains", boxed)]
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
#[lean_obj::lean_export("Lean.Grind.AC.Seq.noAdjacentDuplicates", boxed)]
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
#[lean_obj::lean_export("Lean.Grind.AC.Seq.sharesVar", boxed)]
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

// C entry signatures (owned arguments by value, the `Ordering` as its byte, `Option` results).

#[lean_obj::lean_export("Lean.Grind.AC.Seq.reverse")]
pub fn entry_reverse(s: Seq) -> Seq {
    reverse(&s)
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.compare", boxed, ret_repr = u8)]
pub fn entry_compare(s1: &Seq, s2: &Seq) -> u8 {
    ordering(compare(s1, s2))
}

/// `instOfNatSeq_lean`: `n` as a one-variable sequence.
#[lean_obj::lean_export("Lean.Grind.AC.instOfNatSeq_lean")]
pub fn inst_of_nat_seq(n: Nat) -> Seq {
    Seq::var(n)
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.subseq")]
pub fn entry_subseq(s1: Seq, s2: Seq) -> SubseqResult {
    subseq(&s1, &s2)
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.subset")]
pub fn entry_subset(s1: Seq, s2: Seq) -> SubsetResult {
    subset(&s1, &s2)
}

#[lean_obj::lean_export("Lean.Grind.AC.toSeq?")]
pub fn entry_to_seq(xs: List<Nat>) -> LOption<Seq> {
    LOption::from_option(to_seq(&xs))
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.superposeAC?")]
pub fn entry_superpose_ac(s1: Seq, s2: Seq) -> LOption<Triple> {
    LOption::from_option(superpose_ac(&s1, &s2))
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.superpose?", boxed)]
pub fn entry_superpose(s1: Seq, s2: &Seq) -> LOption<Triple> {
    LOption::from_option(superpose(&s1, s2))
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.firstVar", boxed)]
pub fn entry_first_var(s: &Seq) -> Nat {
    first_var(s).clone()
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.startsWithVar", boxed)]
pub fn entry_starts_with_var(s: &Seq, x: &Nat) -> bool {
    x == first_var(s)
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.lastVar", boxed)]
pub fn entry_last_var(s: &Seq) -> Nat {
    last_var(s).clone()
}

#[lean_obj::lean_export("Lean.Grind.AC.Seq.endsWithVar", boxed)]
pub fn entry_ends_with_var(s: &Seq, x: &Nat) -> bool {
    x == last_var(s)
}

/// `a` (private, `AC/Seq.lean`): `1`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.a",
    module = "Lean.Meta.Tactic.Grind.AC.Seq"
)]
pub fn a() -> lean_obj::Nat {
    lean_obj::Nat::small(1)
}

mod seq_paps {
    lean_obj::import! {
        pub pap fn seq_compare() -> lean_obj::closure::Closure = "l_Lean_Grind_AC_Seq_compare___boxed" / 2;
        pub pap fn seq_concat() -> lean_obj::closure::Closure = "l_Lean_Grind_AC_Seq_concat" / 2;
    }
}

/// `instOrdSeq` (`AC/Seq.lean`: `⟨Seq.compare⟩`, a one-field class: its closure), built once.
#[lean_obj::lean_export(
    "Lean.Grind.AC.instOrdSeq_lean",
    module = "Lean.Meta.Tactic.Grind.AC.Seq"
)]
pub fn inst_ord_seq() -> lean_obj::Obj {
    use lean_obj::Value;
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| seq_paps::seq_compare().into_obj());
    V.get().clone()
}

/// `instAppendSeq` (`AC/Seq.lean`: `⟨Seq.concat⟩`), built once.
#[lean_obj::lean_export(
    "Lean.Grind.AC.instAppendSeq_lean",
    module = "Lean.Meta.Tactic.Grind.AC.Seq"
)]
pub fn inst_append_seq() -> lean_obj::Obj {
    use lean_obj::Value;
    static V: lean_obj::LeanLazy<lean_obj::Obj> =
        lean_obj::LeanLazy::new(|| seq_paps::seq_concat().into_obj());
    V.get().clone()
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_", module = "Lean.Meta.Tactic.Grind.AC.Seq")] pub c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_28();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_0 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_0" = {
        let x_1 = s("_private");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_1 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_1" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_0();
        let x_2 = boxed(0);
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_10" = {
        let x_1 = s("AC");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_11 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_11" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_9();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_12 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_12" = {
        let x_1 = s("Seq");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_13 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_13" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_12();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_11();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_14 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_14" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_13();
        let x_3 = f_l_lean_name_num_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_15 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_15" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_14();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_16 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_16" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_15();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_17 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_17" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_10();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_16();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_18 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_18" = {
        let x_1 = s("term_::_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_19 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_19" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_18();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_17();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_2" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_20 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_20" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_21 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_21" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_20();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_22 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_22" = {
        let x_1 = s("::");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_23 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_23" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_22();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_24 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_24" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_25 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_25" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_24();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_26 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_26" = {
        let x_1 = boxed(65);
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_25();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_27 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_27" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_26();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_23();
        let x_3 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_21();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_28 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_28" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_27();
        let x_2 = boxed(66);
        let x_3 = boxed(65);
        let x_4 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_19();
        let x_5 = ctor(4, [x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_3 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_3" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_2();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_1();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_4 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_4" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_5 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_5" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_4();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_3();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_6 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_6" = {
        let x_1 = s("Tactic");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_7 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_7" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_6();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_5();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_8" = {
        let x_1 = s("Grind");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_9 "_private.Lean.Meta.Tactic.Grind.AC.Seq.0.Lean.Grind.AC.term_::_._closed_9" = {
        let x_1 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_8();
        let x_2 = c_l_private_lean_meta_tactic_grind_ac_seq_0_lean_grind_ac_term_x3a_x3a_00_closed_7();
        let x_3 = f_l_lean_name_str_override(x_2.clone(), x_1.clone());
        x_3
    } }
}
