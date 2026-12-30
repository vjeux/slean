//! What a process keeps of a file that has ended, while others go on (spec 044 FR47, spec 012 FR18): a
//! `lean --lake-worker`, which runs files side by side as `lake build` does. On slean's toolchain.
#![cfg(target_os = "linux")]

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::time::{Duration, Instant};

/// A worker in a directory of its own, both of which go with this.
struct Worker {
    dir: PathBuf,
    process: Child,
    asked: ChildStdin,
    answers: BufReader<ChildStdout>,
}

impl Worker {
    /// One that runs two files at a time.
    fn new(toolchain: &Path) -> Worker {
        let dir = std::env::temp_dir().join(format!("slean-ended-files-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut process = slean_test_env::slean_tool(toolchain, "lean")
            .args(["--lake-worker", "65536", "2"])
            .current_dir(&dir)
            .env("SLEAN_LOG", "env-loader=log")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let asked = process.stdin.take().unwrap();
        let mut answers = BufReader::new(process.stdout.take().unwrap());
        let mut ready = String::new();
        answers.read_line(&mut ready).unwrap();
        assert_eq!(ready.trim(), "ready");
        Worker {
            dir,
            process,
            asked,
            answers,
        }
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    /// Has it run the file `name`, of the text `text`.
    fn runs(&mut self, name: &str, text: &str) {
        self.write(name, text);
        let dir = self.dir.to_string_lossy();
        let request = json!({"id": name, "argv": [name], "cwd": dir, "env": []});
        writeln!(self.asked, "{request}").unwrap();
    }

    /// The next file to end is `name`, and it ends well.
    fn ends(&mut self, name: &str) {
        let mut line = String::new();
        self.answers.read_line(&mut line).unwrap();
        let answer: Value = serde_json::from_str(&line).unwrap();
        let bytes = ["stdout", "stderr"].map(|k| answer[k].as_u64().unwrap_or(0));
        let mut said = vec![0; bytes.iter().sum::<u64>() as usize];
        self.answers.read_exact(&mut said).unwrap();
        let said = String::from_utf8_lossy(&said);
        assert!(
            answer["id"] == name && answer["exit"] == 0,
            "{answer}: {said}"
        );
    }

    /// Whether it has said that the maps of an import are gone.
    fn has_freed_maps(&self) -> bool {
        let log = std::fs::read_to_string(self.dir.join("log"));
        log.is_ok_and(|said| said.contains("imports are gone"))
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Waits until `is_there`, for a minute at most.
fn until(what: &str, is_there: impl Fn() -> bool) {
    let since = Instant::now();
    while !is_there() {
        assert!(since.elapsed() < Duration::from_secs(60), "{what}: never");
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// A command of a file's that waits until `name` is there.
fn waits_for(name: &str) -> String {
    let is_there = format!("System.FilePath.pathExists \"{name}\"");
    format!("run_cmd (do while !(← {is_there}) do IO.sleep 5 : IO Unit)\n")
}

/// A file's beginning: it checks something of its own and runs code of its own in its environment, goes through the maps of its import (which are made for that: spec 012
/// FR45), and says then that it's there.
fn begins(name: &str) -> String {
    let own =
        format!("theorem t_{name} : 1 + 1 = 2 := by decide\ndef n_{name} := 3\n#eval n_{name}");
    let many = "env.constants.map₁.fold (fun n _ _ => n + 1) 0 > 1000";
    let maps = format!("run_cmd (do let env ← Lean.getEnv; unless {many} do throwError \"few\")");
    format!(
        "import Lean\n{own}\n{maps}\nrun_cmd (IO.FS.writeFile \"{name}-is-there\" \"\" : IO Unit)\n"
    )
}

/// spec 012 FR18, spec 044 FR47: the maps that an ended file's import made go though another file of the
/// process still runs, and imports nothing more: whoever keeps something of an environment for as long as others
/// have it (the kernel does, with its maps) is asked after all of these. (Red first: they went when the next
/// file ended. So 31 imports over Mathlib lay there, 45 MiB each, beside the 32 that ran.)
#[test]
fn an_ended_files_maps_go_while_others_run() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let mut worker = Worker::new(&toolchain);
    let first = begins("first") + &waits_for("first-may-end");
    worker.runs("First.lean", &first);
    // (it has run something after the first one: so that isn't the last one whose environment compiled code goes by)
    let goes_on = waits_for("first-has-ended") + "#eval n_second\n" + &waits_for("second-may-end");
    worker.runs("Second.lean", &(begins("second") + &goes_on));
    let are_there = |names: [&str; 2]| names.iter().all(|name| worker.dir.join(name).exists());
    until("both are there", || {
        are_there(["first-is-there", "second-is-there"])
    });
    assert!(!worker.has_freed_maps(), "whose, while both run?");
    worker.write("first-may-end", "");
    worker.ends("First.lean");
    worker.write("first-has-ended", "");
    until("the first one's maps are gone", || worker.has_freed_maps());
    worker.write("second-may-end", "");
    worker.ends("Second.lean");
}
