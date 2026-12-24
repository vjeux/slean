//! spec 040 FR101: what long items cost: `perf/instructions.tsv` says how many user-space instructions slean retires for each
//! of lean-bench's programs and for every long one of Lean's tests and of Mathlib's modules, which depends on no machine's
//! load, and an item that takes too many more fails its check. (Dec 22: a kernel fix took one of Lean's tests from 23 to 57 G
//! instructions, where stock Lean takes 34, and nothing said so: every output was right.)

use std::collections::BTreeMap;
use std::path::Path;

const LIST: &str = "perf/instructions.tsv";

/// A shorter item has no line: 20 G instructions are about six seconds.
const LONG: f64 = 20.0;

/// lean-bench's programs run in one thread and without the JIT, the same work each time.
const PROGRAMS: &str = "lean-bench";

/// An item, and the G instructions of slean's side and of the reference's, where they were counted.
pub(crate) type Cost = (String, Option<f64>, Option<f64>);

/// Whether `now` G instructions are too many where there were `was`: a twentieth more for a program of lean-bench; for
/// another item, whose threads take one path or the other, a quarter more and 6 G.
fn too_many(corpus: &str, was: f64, now: f64) -> bool {
    match corpus {
        PROGRAMS => now > was * 1.05,
        _ => now > was * 1.25 && now > was + 6.0,
    }
}

/// The list's lines of `corpus`: an item, and its G instructions.
fn lines<'a>(list: &'a str, corpus: &str) -> BTreeMap<&'a str, f64> {
    let line = |l: &'a str| {
        let [of, item, cost] = l.split('\t').collect::<Vec<_>>()[..] else {
            return None;
        };
        (of == corpus).then_some((item, cost.parse().ok()?))
    };
    list.lines().filter_map(line).collect()
}

/// The items of `now` that take too many more than their line in `list`, or that are long and have none, the worst first.
fn slower(list: &str, corpus: &str, now: &[Cost]) -> Vec<String> {
    let lines = lines(list, corpus);
    let mut worse: Vec<(f64, String)> = vec![];
    for (item, cost, reference) in now {
        let Some(cost) = *cost else { continue };
        let of = reference.map_or(String::new(), |r| format!(", the reference {r:.1}"));
        match lines.get(&**item) {
            Some(&was) if too_many(corpus, was, cost) => {
                let said = format!("{item}: {was:.1} to {cost:.1} G instructions{of}");
                worse.push((cost / was, said));
            }
            None if cost > LONG * 1.25 => {
                worse.push((
                    1.0,
                    format!("{item}: no line, {cost:.1} G instructions{of}"),
                ));
            }
            _ => {}
        }
    }
    worse.sort_by(|a, b| b.0.total_cmp(&a.0));
    worse.into_iter().map(|(_, said)| said).collect()
}

/// `list` with the lines of `corpus` as `now` says.
fn written(list: &str, corpus: &str, now: &[Cost]) -> String {
    let other = |l: &&str| l.starts_with('#') || !l.starts_with(&format!("{corpus}\t"));
    let mut lines: Vec<String> = list.lines().filter(other).map(str::to_string).collect();
    let long = |c: f64| corpus == PROGRAMS || c > LONG;
    for (item, cost, _) in now {
        if let Some(cost) = cost.filter(|c| long(*c)) {
            lines.push(format!("{corpus}\t{item}\t{cost:.1}"));
        }
    }
    lines.sort_by_key(|l| (!l.starts_with('#'), l.clone()));
    lines.join("\n") + "\n"
}

/// Compares what the items of `corpus` took with their lines, or writes these.
pub(crate) fn check(root: &Path, corpus: &str, now: &[Cost], write: bool) -> Result<(), String> {
    let at = root.join(LIST);
    let failed = |e: std::io::Error| format!("{}: {e}", at.display());
    let list = std::fs::read_to_string(&at).map_err(failed)?;
    let counted = now.iter().filter(|c| c.1.is_some()).count();
    if counted == 0 {
        return Err(format!(
            "{corpus}: no item's instructions were counted (`perf stat -e instructions:u`)"
        ));
    }
    if write {
        std::fs::write(&at, written(&list, corpus, now)).map_err(failed)?;
        println!("{corpus}: {counted} item(s) counted, the long ones written to {LIST}");
        return Ok(());
    }
    let worse = slower(&list, corpus, now);
    if worse.is_empty() {
        println!(
            "{corpus}: {counted} item(s) counted, none takes too many instructions more than {LIST} says"
        );
        return Ok(());
    }
    let more = worse.len().saturating_sub(20);
    let shown = worse[..worse.len() - more].join("; ");
    Err(format!(
        "{corpus}: {} item(s) are SLOWER than {LIST} says: {shown}; {more} more (a commit that means it raises the line, and says why)",
        worse.len()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    const ITEMS: &str = "# what this is\nlean-bench\tcore/simp\t40.0\nlean-tests\ta.lean\t23.0\nlean-tests\tlong.lean\t100.0\n";

    fn cost(item: &str, g: f64) -> Cost {
        (item.to_string(), Some(g), Some(34.0))
    }

    /// spec 040 FR101: an item of Lean's tests is slower with a quarter and 6 G more than its line, a program of lean-bench with
    /// a twentieth more; a long one without a line is named; one that was not counted, and a short one, are not.
    #[test]
    fn an_item_that_takes_too_much_more_than_its_line_is_named() {
        let of = |corpus, now: &[Cost]| slower(ITEMS, corpus, now);
        let fine = [
            cost("a.lean", 28.9),
            cost("long.lean", 124.0),
            cost("short", 24.0),
        ];
        assert!(of("lean-tests", &fine).is_empty());
        let now = [
            cost("long.lean", 126.0),
            cost("a.lean", 57.0),
            cost("new.lean", 26.0),
        ];
        assert_eq!(
            of("lean-tests", &now),
            [
                "a.lean: 23.0 to 57.0 G instructions, the reference 34.0",
                "long.lean: 100.0 to 126.0 G instructions, the reference 34.0",
                "new.lean: no line, 26.0 G instructions, the reference 34.0",
            ]
        );
        assert!(of("lean-tests", &[("a.lean".into(), None, None)]).is_empty());
        assert!(of(PROGRAMS, &[cost("core/simp", 41.9)]).is_empty());
        assert_eq!(of(PROGRAMS, &[cost("core/simp", 42.1)]).len(), 1);
    }

    /// spec 040 FR101: `--write` gives a corpus the lines of its long items, and leaves the others'.
    #[test]
    fn a_corpus_has_its_lines_written() {
        let now = [cost("b.lean", 30.04), cost("short.lean", 3.0)];
        let text = written(ITEMS, "lean-tests", &now);
        assert_eq!(
            text,
            "# what this is\nlean-bench\tcore/simp\t40.0\nlean-tests\tb.lean\t30.0\n"
        );
        assert!(slower(&text, "lean-tests", &now).is_empty());
        let programs = written(&text, PROGRAMS, &[cost("core/omega", 3.0)]);
        assert!(programs.contains("lean-bench\tcore/omega\t3.0\nlean-tests\tb.lean"));
    }

    /// spec 040 FR101: the list there is has lines that are read, each item's once.
    #[test]
    fn the_lists_lines_are_read() {
        let text = std::fs::read_to_string(crate::util::repo_root().join(LIST)).unwrap();
        let all = text.lines().filter(|l| !l.starts_with('#')).count();
        let read = [PROGRAMS, "lean-tests", "mathlib-modules"].map(|c| lines(&text, c).len());
        assert!(read.iter().all(|n| *n > 5), "{read:?}");
        assert_eq!(read.iter().sum::<usize>(), all);
    }
}
