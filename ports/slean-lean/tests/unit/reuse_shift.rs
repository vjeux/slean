//! Unit tests of `slean_lean::reuse::shift` (the crate's library has no unit-test target: spec 004 FR34).

use lean_obj::Nat;
use lean_types::lean::data::position::Position;
use lean_types::prelude::*;
use slean_lean::reuse::fast::edit;
use slean_lean::reuse::shift::Shift;

/// Where `Shift` puts each line, from 0, of a text of nine lines whose edited command stands on the lines 3 and 4.
fn places(new_command: &str, lines: impl IntoIterator<Item = Nat>) -> Vec<Option<Nat>> {
    let old = "0\n1\n2\n3\n4\n5\n6\n7\n8\n";
    let new = old.replace("3\n4\n", new_command);
    let shift = Shift::of(old, &new, &edit(old, &new).unwrap(), 6, 10).unwrap();
    lines.into_iter().map(|n| shift.line(&n)).collect()
}

/// spec 043 FR24: a line above the edited commands stays, one below them moves by the lines the edit added or
/// took, one of theirs is known no more; a line is a number of any size (spec 002 FR35).
#[test]
fn only_what_stands_below_the_edit_moves() {
    let lines = [0, 2, 3, 4, 5, 8].map(Nat::small);
    let at = |n: usize| Some(Nat::small(n));
    assert_eq!(
        places("3\n\n\n4\n", lines.clone()),
        [at(0), at(2), None, None, at(7), at(10)]
    );
    assert_eq!(
        places("34\n", lines),
        [at(0), at(2), None, None, at(4), at(7)]
    );
    let big = Nat::from_u64(u64::MAX).add(&Nat::small(5));
    let after = big.add(&Nat::small(2));
    assert_eq!(places("3\n\n\n4\n", [big]), [Some(after)]);
}

/// spec 043 FR24: lines alone move where the first command below the edit is the first on its line, indented as before.
/// Behind another one its columns move too, by the edit's letters: "é" has as many bytes as "ab".
#[test]
fn a_command_that_shares_a_line_with_the_edit_is_no_later_one() {
    let shift = |old: &str, new: &str| {
        let below = old.find("below").unwrap();
        Shift::of(old, new, &edit(old, new).unwrap(), 0, below).is_ok()
    };
    assert!(shift("a\nbelow\n", "a\n\nb\nbelow\n"));
    assert!(shift("  a\n  below\n", "  a\nb\n  below\n"));
    for (old, new) in [
        ("a below\n", "aaa below\n"),
        ("é below\n", "ab below\n"),
        ("a\nb below\n", "a\n\nb below\n"),
        ("a\n  below\n", "a\n    below\n"),
        ("a\nbelow\n", "a below\n"),
        ("a below\n", "a\nbelow\n"),
    ] {
        assert!(!shift(old, new), "{old:?} {new:?}");
    }
}

/// spec 043 FR24: Lean's positions count lines from 1, and columns stay; a position with the line 0, which no text has,
/// stays as it is.
#[test]
fn lean_s_positions_count_lines_from_one() {
    let (old, new) = ("a\nb\nc\nd\n", "a\nb\n\nc\nd\n");
    let shift = Shift::of(old, new, &edit(old, new).unwrap(), 2, 4).unwrap();
    let at = |line, column| Position::mk(Nat::small(line), Nat::small(column));
    let place = |line| {
        shift
            .position(&at(line, 7))
            .map(|p| (p.line().clone(), p.column().clone()))
    };
    let is = |line| Some((Nat::small(line), Nat::small(7)));
    assert_eq!(
        [0, 1, 2, 3, 4].map(place),
        [is(0), is(1), None, is(4), is(5)]
    );
}
