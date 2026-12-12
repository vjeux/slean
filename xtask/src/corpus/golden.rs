//! `corpus golden` (spec 041 FR11): a package's own stdin/stdout golden tests (the REPL's
//! `test/*.in` against `*.expected.out`), run with each side's build of the package, each output
//! compared with the expected one and with the other sides' byte for byte. The way the package's
//! own test script runs them: one test per `*.in` in bytewise name order, the input on stdin,
//! stdout and stderr together, with the side's toolchain first on `PATH`.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// One side: a build tree and the toolchain that built it.
#[derive(Clone, Debug)]
pub struct Side {
    pub tree: PathBuf,
    pub toolchain: PathBuf,
}

/// Parses `TREE=TOOLCHAIN`.
pub fn parse_side(s: &str) -> Result<Side, String> {
    let (t, tc) = s
        .split_once('=')
        .ok_or_else(|| format!("--side {s}: expected TREE=TOOLCHAIN"))?;
    Ok(Side {
        tree: PathBuf::from(t),
        toolchain: PathBuf::from(tc),
    })
}

/// The tests of `dir`: the stems of its `*.in` files that have a `*.expected.out`, in bytewise
/// order (the test script sets `LC_COLLATE=C`).
pub fn tests_in(dir: &Path) -> Result<Vec<String>, String> {
    let mut v = vec![];
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let name = e.map_err(|e| e.to_string())?.file_name();
        let name = name.to_string_lossy();
        if let Some(stem) = name.strip_suffix(".in")
            && dir.join(format!("{stem}.expected.out")).is_file()
        {
            v.push(stem.to_string());
        }
    }
    v.sort();
    Ok(v)
}

/// Runs `cmd` (its program looked up in the toolchain's `bin` when it has no `/`, else relative
/// to `cwd`) in `cwd` with `input` on stdin, stdout and stderr together into `out`, with `env`
/// on top of `HOME` and `PATH`.
pub(crate) fn run_one(
    side: &Side,
    cwd: &Path,
    cmd: &[String],
    input: &Path,
    out: &Path,
    timeout_s: u64,
    env: &[(&str, &str)],
) -> Result<String, String> {
    let (prog, args) = cmd.split_first().ok_or("corpus golden: no --cmd")?;
    let bin = side.toolchain.join("bin");
    let program = if prog.contains('/') {
        cwd.join(prog)
    } else {
        bin.join(prog)
    };
    let f = std::fs::File::create(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let f2 = f.try_clone().map_err(|e| e.to_string())?;
    let stdin = std::fs::File::open(input).map_err(|e| format!("{}: {e}", input.display()))?;
    let path = format!("{}:/usr/bin:/bin", bin.display());
    let mut child = Command::new(&program)
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .env("HOME", std::env::var_os("HOME").unwrap_or_default())
        .env("PATH", path)
        .envs(env.iter().copied())
        .stdin(Stdio::from(stdin))
        .stdout(Stdio::from(f))
        .stderr(Stdio::from(f2))
        .spawn()
        .map_err(|e| format!("{}: {e}", program.display()))?;
    let start = std::time::Instant::now();
    loop {
        if let Some(st) = child.try_wait().map_err(|e| e.to_string())? {
            return Ok(match st.code() {
                Some(c) => format!("exit {c}"),
                None => "killed by a signal".to_string(),
            });
        }
        if start.elapsed().as_secs() > timeout_s {
            let _ = child.kill();
            let _ = child.wait();
            return Ok("timed out".to_string());
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// One test's verdicts: each side against the expected output, and the sides against each other.
#[derive(Debug, PartialEq, Eq)]
pub struct Row {
    pub test: String,
    pub matches_expected: Vec<bool>,
    pub sides_agree: bool,
    pub exits: Vec<String>,
}

/// Runs every test of `<tree>/<cwd>/<tests>` on every side; outputs go to `<out>/<side
/// index>/<test>.out`. Returns the rows.
pub fn run(
    sides: &[Side],
    cwd: &str,
    tests: &str,
    cmd: &[String],
    out: &Path,
    timeout_s: u64,
) -> Result<Vec<Row>, String> {
    let first = sides.first().ok_or("corpus golden: no --side")?;
    let names = tests_in(&first.tree.join(cwd).join(tests))?;
    if names.is_empty() {
        return Err(format!(
            "no *.in with a *.expected.out in {}",
            first.tree.join(cwd).join(tests).display()
        ));
    }
    for i in 0..sides.len() {
        std::fs::create_dir_all(out.join(i.to_string())).map_err(|e| e.to_string())?;
    }
    let mut rows = vec![];
    for name in &names {
        let mut outputs = vec![];
        let mut exits = vec![];
        let mut matches_expected = vec![];
        for (i, s) in sides.iter().enumerate() {
            let dir = s.tree.join(cwd);
            let input = dir.join(tests).join(format!("{name}.in"));
            let o = out.join(i.to_string()).join(format!("{name}.out"));
            exits.push(run_one(s, &dir, cmd, &input, &o, timeout_s, &[])?);
            let got = std::fs::read(&o).map_err(|e| e.to_string())?;
            let want = std::fs::read(dir.join(tests).join(format!("{name}.expected.out")))
                .map_err(|e| e.to_string())?;
            matches_expected.push(got == want);
            outputs.push(got);
        }
        let sides_agree = outputs.windows(2).all(|w| w[0] == w[1]);
        rows.push(Row {
            test: name.clone(),
            matches_expected,
            sides_agree,
            exits,
        });
    }
    Ok(rows)
}

/// The report: one line per test that is not passed identically by every side, then totals.
pub fn report(rows: &[Row], nsides: usize) -> Vec<String> {
    let mut lines = vec![];
    for r in rows {
        if r.sides_agree && r.matches_expected.iter().all(|m| *m) {
            continue;
        }
        let per: Vec<String> = (0..nsides)
            .map(|i| {
                format!(
                    "side {i}: {} ({})",
                    if r.matches_expected[i] {
                        "as expected"
                    } else {
                        "differs from expected"
                    },
                    r.exits[i]
                )
            })
            .collect();
        lines.push(format!(
            "{}: {}; sides {}",
            r.test,
            per.join(", "),
            if r.sides_agree { "agree" } else { "DIFFER" }
        ));
    }
    let agree = rows.iter().filter(|r| r.sides_agree).count();
    let per_side: Vec<String> = (0..nsides)
        .map(|i| {
            format!(
                "side {i} {}/{} as expected",
                rows.iter().filter(|r| r.matches_expected[i]).count(),
                rows.len()
            )
        })
        .collect();
    lines.push(format!(
        "{} tests: sides byte-identical on {agree}/{}; {}",
        rows.len(),
        rows.len(),
        per_side.join(", ")
    ));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 041 FR11: the tests are the `*.in` files with an expected output, in bytewise order,
    /// and a side's output is compared with the expected one and with the other side's.
    #[test]
    fn golden_tests_compare_each_side_with_expected_and_each_other() {
        let d = std::env::temp_dir().join(format!("slean-golden-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let t = d.join("tree").join("test");
        std::fs::create_dir_all(&t).unwrap();
        for (n, inp, exp) in [("bla", "x", "x"), ("bla2", "y", "y"), ("Big", "z", "Z")] {
            std::fs::write(t.join(format!("{n}.in")), inp).unwrap();
            std::fs::write(t.join(format!("{n}.expected.out")), exp).unwrap();
        }
        std::fs::write(t.join("lonely.in"), "q").unwrap();
        assert_eq!(tests_in(&t).unwrap(), vec!["Big", "bla", "bla2"]);
        // `cat` as the program under test: the output is the input.
        let tc = d.join("tc");
        std::fs::create_dir_all(tc.join("bin")).unwrap();
        let side = Side {
            tree: d.join("tree"),
            toolchain: tc,
        };
        let rows = run(
            &[side.clone(), side],
            ".",
            "test",
            &["/bin/cat".to_string()],
            &d.join("out"),
            30,
        )
        .unwrap();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0].matches_expected, vec![false, false]);
        assert!(rows[0].sides_agree);
        assert!(rows[1].matches_expected.iter().all(|m| *m));
        let rep = report(&rows, 2);
        assert_eq!(
            rep.last().unwrap(),
            "3 tests: sides byte-identical on 3/3; side 0 2/3 as expected, side 1 2/3 as expected"
        );
        let _ = std::fs::remove_dir_all(&d);
    }
}
