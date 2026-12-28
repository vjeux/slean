//! What `grind`'s solver for whole numbers takes in heartbeats, beside stock Lean, which is asked in the test's own run.

use std::path::{Path, PathBuf};

/// What the `lean` of the toolchain `of` prints of `file`, a program beside this one.
fn said(of: &Path, file: &str) -> Vec<String> {
    let out = std::process::Command::new(of.join("bin/lean"))
        .arg(file)
        .current_dir(slean_test_env::root().join("ports/slean-lean/tests/unit"))
        .env("LEAN_SYSROOT", of)
        .output()
        .expect("lean runs");
    let said = String::from_utf8(out.stdout).unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}: {err}{said}", of.display());
    said.lines().map(str::to_owned).collect()
}

/// Stock Lean's toolchain and slean's.
fn both() -> Option<[PathBuf; 2]> {
    let (stock, slean) = slean_test_env::stock_lean().zip(slean_test_env::slean_toolchain())?;
    Some([stock, slean])
}

/// spec 001 FR5: a step of `cutsat`'s search takes no more heartbeats than in stock Lean, but for 5 or one in a hundred of them, and all of a
/// search's steps together between eight tenths of stock Lean's and one in a hundred more. (Of one file each program's counts are the same in
/// every run; stock Lean's own change by as much as that when only the file's text does. While one number stood for every step, some counted
/// half as much again and others two thirds, and a search could end just below the limit where stock Lean stops: its proof then took four
/// minutes and 16 GB.)
#[test]
fn steps_of_cutsat_count_as_in_stock_lean() {
    let Some(both) = both() else { return };
    let goals = both.map(|of| {
        let goal = |l: &String| {
            let (name, steps) = l.split_once(' ').unwrap_or_else(|| panic!("{l}"));
            let steps = steps.trim_matches(['[', ']']).split(", ");
            let steps: Vec<u64> = steps.map(|n| n.parse().expect(l)).collect();
            (name.to_owned(), steps)
        };
        let lines = said(&of, "grind_heartbeats_of_steps.lean");
        lines.iter().map(goal).collect::<Vec<_>>()
    });
    let [stock, ours] = &goals;
    assert_eq!((stock.len(), ours.len()), (6, 6));
    for ((name, leans), (its, steps)) in stock.iter().zip(ours) {
        assert_eq!((name, leans.len()), (its, steps.len()));
        let above = |(a, b): &(&u64, &u64)| **a > **b + (**b / 100).max(5);
        let above: Vec<_> = steps.iter().zip(leans).filter(above).collect();
        assert!(above.is_empty(), "{name}: above stock Lean's: {above:?}");
        let (all, of) = (steps.iter().sum::<u64>(), leans.iter().sum::<u64>());
        let most = of + leans.len() as u64 + of / 100;
        assert!(all <= most && 10 * all >= 8 * of, "{name}: {all} of {of}");
    }
}

/// spec 001 FR5: `LeCnstr.norm` and the four `reorder`s that a program calls by themselves take no more heartbeats than in stock Lean, with
/// numbers of 1, 12 and 200 digits. (48 of these 84 kinds were above when the numbers of each result were made again on the count.)
#[test]
fn calls_of_cutsats_functions_count_no_more_than_in_stock_lean() {
    let Some(both) = both() else { return };
    let [stock, ours] = both.map(|of| said(&of, "grind_heartbeats_of_calls.lean"));
    assert_eq!((stock.len(), ours.len()), (84, 84));
    let count = |l: &str| -> (String, u64) {
        let (what, n) = l.rsplit_once(": ").unwrap_or_else(|| panic!("{l}"));
        (what.to_owned(), n.parse().expect(l))
    };
    for (leans, l) in stock.iter().zip(&ours) {
        let ((what, most), (its, n)) = (count(leans), count(l));
        assert_eq!(what, its);
        assert!(n <= most, "{what}: {n}, and in stock Lean {most}");
    }
}
