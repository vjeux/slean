//! slean_lean::elab::quotation::elab: how many holes a pattern gets that a quotation's alternative left out.

use lean_obj::Nat;
use lean_types::init::prelude::{Syntax, SyntaxApi as _, TSyntax};
use lean_types::lean::elab::quotation::{HeadCheck, HeadCheckApi as _};
use lean_types::{List, ListApi as _, Prod, ProdApi as _};
use slean_lean::elab::quotation::elab::no_op_match_adapt_pats;

/// The patterns of an alternative of one, once `before` and `behind` elements around a `..` have holes.
fn patterns(before: &Nat, behind: &Nat) -> usize {
    let stx = || TSyntax::from_obj(Syntax::missing().into_obj());
    let alt = Prod::new(List::from_vec(vec![stx()]), stx());
    let taken = HeadCheck::slice(before.clone(), behind.clone());
    no_op_match_adapt_pats(&taken, alt).fst().iter().count()
}

/// spec 002 FR35: a pattern `#[a, .., b]` gets a hole for each element before the `..`, for the `..` and for each behind it. More
/// holes than memory has room for end the process as they do in Lean, out of memory: 2^64 of them were none, which proved `False`.
#[test]
fn a_pattern_with_more_holes_than_memory_holds() {
    const CHILD: &str = "SLEAN_HOLES_CHILD";
    let two = |e: u64| Nat::small(2).pow(&Nat::from_u64(e));
    if let Ok(case) = std::env::var(CHILD) {
        let (before, behind) = match case.as_str() {
            "before" => (two(64).sub(&Nat::small(1)), Nat::small(0)),
            "behind" => (Nat::small(0), two(64)),
            _ => (two(63), two(63)),
        };
        unreachable!("{} patterns", patterns(&before, &behind));
    }
    assert_eq!(patterns(&Nat::small(0), &Nat::small(0)), 2);
    assert_eq!(patterns(&Nat::small(2), &Nat::small(1)), 5);
    for case in ["before", "behind", "both"] {
        let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                "elab_quotation_elab::a_pattern_with_more_holes_than_memory_holds",
            ])
            .env(CHILD, case)
            .output()
            .expect("the child ran");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{case}: {stderr}");
        assert!(stderr.contains("out of memory"), "{case}: {stderr}");
    }
}
