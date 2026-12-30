//! Unit tests of `slean_lean::reuse::shift` (the crate's library has no unit-test target: spec 004 FR34).

use lean_obj::Nat;
use lean_types::lean::data::lsp::basic_aux as lsp;
use lean_types::prelude::*;
use slean_lean::reuse::fast::edit;
use slean_lean::reuse::shift::{Said, Shift};

/// A text of nine lines whose edited command begins on the line 3, after another one, and ends with the line 4; the one
/// that begins there has a character of two UTF-16 units.
const OLD: &str = "0\n1\n2\n𝔸 3\n4\n5\n6\n7\n8\n";

fn shift(command: &str) -> Shift {
    let new = OLD.replace("3\n4\n", command);
    let at = |text: &str| OLD.find(text).unwrap();
    let edit = edit(OLD, &new).unwrap();
    Shift::of(OLD, &new, &edit, at("3"), at("5")).unwrap()
}

fn range(lines: [&Nat; 2], characters: [usize; 2]) -> lsp::Range {
    let [start, end] = [0, 1].map(|i| {
        let character = Nat::small(characters[i]);
        lsp::Position::mk(lines[i].clone(), character)
    });
    lsp::Range::mk(start, end)
}

/// spec 043 FR24: a place above the edited commands stays, one below them moves by the lines the edit added or
/// took, one of theirs is known no more; a line is a number of any size (spec 002 FR35).
#[test]
fn only_what_stands_below_the_edit_moves() {
    let place = |shift: Shift, line: &Nat| {
        let moved = shift.lsp_range(&range([line, line], [7, 8]))?;
        assert_eq!(moved.start().line(), moved.end().line());
        assert_eq!(moved.start().character(), &Nat::small(7));
        Some(moved.start().line().clone())
    };
    let is = |n: usize| Some(Nat::small(n));
    let (longer, shorter) = (shift("3\n\n\n4\n"), shift("34\n"));
    let lines = [0, 2, 3, 4, 5, 8].map(Nat::small);
    let after = [is(0), is(2), None, None, is(7), is(10)];
    assert_eq!(lines.each_ref().map(|n| place(longer, n)), after);
    let after = [is(0), is(2), None, None, is(4), is(7)];
    assert_eq!(lines.each_ref().map(|n| place(shorter, n)), after);
    let big = Nat::from_u64(u64::MAX).add(&Nat::small(5));
    let after = big.add(&Nat::small(2));
    assert_eq!(place(longer, &big), Some(after));
}

/// spec 043 FR24: lines alone move where the same stands before the first command below the edit on its line: blanks, or what the
/// parser gave up at. Behind an edit there its columns move too, by the edit's letters: "é" has as many bytes as "ab".
#[test]
fn a_command_that_shares_a_line_with_the_edit_is_no_later_one() {
    let shift = |old: &str, new: &str| {
        let below = old.find("below").unwrap();
        Shift::of(old, new, &edit(old, new).unwrap(), 0, below).is_ok()
    };
    assert!(shift("a\nbelow\n", "a\n\nb\nbelow\n"));
    assert!(shift("  a\n  below\n", "  a\nb\n  below\n"));
    assert!(shift("a\nb below\n", "a\n\nb below\n"));
    assert!(shift("a\nb below\n", "aa\nb below\n"));
    for (old, new) in [
        ("a below\n", "aaa below\n"),
        ("é below\n", "ab below\n"),
        ("a\nb below\n", "a\nbb below\n"),
        ("a\n  below\n", "a\n    below\n"),
        ("a\nbelow\n", "a below\n"),
        ("a below\n", "a\nbelow\n"),
    ] {
        assert!(!shift(old, new), "{old:?} {new:?}");
    }
}

/// spec 031 FR99: on the line that the edited commands start on, what stands before them stays, by the columns the
/// range counts in; a range may end where they start.
#[test]
fn what_stands_before_the_edit_on_its_first_line_stays() {
    let three = Nat::small(3);
    let stays = |from, to| {
        let r = range([&three, &three], [from, to]);
        let moved = shift("3\n\n4\n").lsp_range(&r);
        assert!(moved.as_ref().is_none_or(|m| m.end().line() == &three));
        moved.is_some()
    };
    // (the client's columns: the letter has two, the blank one)
    assert!(stays(0, 2) && stays(0, 3));
    assert!(!stays(0, 4) && !stays(3, 4));
}

/// spec 031 FR99: a diagnostic in the command's own lines moves with them, to the end of the file for the last one; the
/// early report has no other.
#[test]
fn a_diagnostic_goes_with_its_command() {
    let at = |text: &str| OLD.find(text).unwrap();
    let place = |said: Said, line| {
        let n = Nat::small(line);
        let moved = said.own_range(&range([&n, &n], [0, 1]))?;
        moved.start().line().to_u64()
    };
    let shift = shift("3\n\n4\n");
    // (the command on the lines 6 and 7, and one on the line 8, which ends the file on the line 9)
    let (middle, end) = ((at("6"), at("8")), (at("8"), OLD.len()));
    let [middle, end] = [middle, end].map(|bytes| shift.said_by(OLD, bytes));
    let lines = [0, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    let after = lines.map(|line| (place(middle, line), place(end, line)));
    let nobody = (None, None);
    let is = [nobody, nobody, nobody, nobody, nobody];
    let own = [(Some(7), None), (Some(8), None), (None, Some(9))];
    let last = [(None, Some(10)), nobody];
    assert_eq!(after[..5], is);
    assert_eq!(after[5..8], own);
    assert_eq!(after[8..], last);
}
