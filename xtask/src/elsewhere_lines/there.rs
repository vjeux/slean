//! What runs the lines of `cargo xtask elsewhere` on GitHub's machine (spec 040 FR137): a program of its own, which `elsewhere.yml` compiles there with
//! `rustc` alone in a second, since a machine with three processors needs a quarter of an hour for xtask. `there BASH`: each line of `$ASKED` is given to
//! that bash, one after the other, whatever became of the one before, and ended with everything that it started after `$MINUTES`. What it said is in
//! `said/<number>.txt`, and how each ended in `said/lines.txt`. Its exit code is 0 if every line's was.

use std::fs::File;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// How a line ended, and after how many seconds.
#[derive(Debug, PartialEq)]
enum End {
    Exit(i32),
    /// It ran longer than it may.
    TooLong,
}

/// The line of `lines.txt` for the line `number`.
fn told(number: usize, line: &str, end: &End, seconds: u64) -> String {
    let how = match end {
        End::Exit(code) => format!("exit {code}"),
        End::TooLong => "exit 124 (it was ended)".into(),
    };
    format!("{number}: {how}, {seconds} s: {line}\n")
}

/// Ends `child` and what it started.
fn end_all(child: &mut Child) {
    let id = child.id().to_string();
    let _ = match cfg!(windows) {
        true => Command::new("taskkill")
            .args(["/PID", &id, "/T", "/F"])
            .output(),
        // (its own group, by `process_group`)
        false => Command::new("kill")
            .args(["-KILL", "--", &format!("-{id}")])
            .output(),
    };
    let _ = child.kill();
    let _ = child.wait();
}

/// Runs `line` with `bash`, its output in `file`, for `limit` at most.
fn run(bash: &str, line: &str, file: &Path, limit: Duration) -> std::io::Result<End> {
    let out = File::create(file)?;
    let mut command = Command::new(bash);
    command.args(["-c", line]).stdin(Stdio::null());
    command.stdout(out.try_clone()?).stderr(out);
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut command, 0);
    let begun = Instant::now();
    let mut child = command.spawn()?;
    loop {
        if let Some(status) = child.try_wait()? {
            // (a signal's number isn't asked: that it ended it is said by -1)
            return Ok(End::Exit(status.code().unwrap_or(-1)));
        }
        if begun.elapsed() > limit {
            end_all(&mut child);
            return Ok(End::TooLong);
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Runs each of `lines` and writes what they said into `said`: whether all were right.
fn all(bash: &str, lines: &str, said: &Path, limit: Duration) -> std::io::Result<bool> {
    std::fs::create_dir_all(said)?;
    let (mut right, mut ended) = (true, String::new());
    let lines = lines.lines().map(str::trim).filter(|l| !l.is_empty());
    for (number, line) in (1..).zip(lines) {
        println!("::group::{number}: {line}");
        let (file, begun) = (said.join(format!("{number}.txt")), Instant::now());
        let end = run(bash, line, &file, limit)?;
        let text = std::fs::read(&file)?;
        let text = String::from_utf8_lossy(&text);
        let last: Vec<&str> = text.lines().rev().take(100).collect();
        last.iter().rev().for_each(|l| println!("{l}"));
        let told = told(number, line, &end, begun.elapsed().as_secs());
        println!("::endgroup::\n{}", told.trim_end());
        right &= end == End::Exit(0);
        ended += &told;
        // (after each: the machine may be taken in the middle)
        std::fs::write(said.join("lines.txt"), &ended)?;
    }
    Ok(right)
}

#[allow(dead_code)] // (this program's own, and xtask has the module for its tests alone)
fn main() {
    let var = |name: &str| std::env::var(name).unwrap_or_default();
    let bash = std::env::args().nth(1).unwrap_or("bash".into());
    let minutes = var("MINUTES").parse().unwrap_or(60);
    let limit = Duration::from_secs(60 * minutes);
    match all(&bash, &var("ASKED"), Path::new("said"), limit) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("elsewhere: {e}");
            std::process::exit(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR137: every line runs whatever became of the one before, one that hangs is ended with all that it started, and each one's
    /// output and end are told.
    #[test]
    fn every_line_runs_and_none_hangs() {
        let said =
            std::env::temp_dir().join(format!("slean-elsewhere-there-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&said);
        let begun = Instant::now();
        let lines = "echo one; exit 3\n\n  echo two >&2\nsleep 60 & echo $!; wait\nexit 0\n";
        let right = all("bash", lines, &said, Duration::from_secs(2)).unwrap();
        assert!(!right && begun.elapsed() < Duration::from_secs(30));
        let read = |name: &str| std::fs::read_to_string(said.join(name)).unwrap();
        assert_eq!([read("1.txt"), read("2.txt")], ["one\n", "two\n"]);
        let ends: Vec<_> = super::super::ended_lines(&read("lines.txt"));
        assert_eq!(ends, [(1, false), (2, true), (3, false), (4, true)]);
        assert!(read("lines.txt").contains("3: exit 124 (it was ended), 2 s: sleep 60"));
        #[cfg(target_os = "linux")]
        {
            let sleeper = Path::new("/proc").join(read("3.txt").trim()).join("comm");
            let is = std::fs::read_to_string(sleeper).unwrap_or_default();
            assert!(is.trim() != "sleep", "it still sleeps");
        }
        assert!(all("bash", "true\n", &said, Duration::from_secs(9)).unwrap());
        let _ = std::fs::remove_dir_all(&said);
    }
}
