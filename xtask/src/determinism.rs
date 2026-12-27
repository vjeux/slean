//! spec 004 FR59: `cargo xtask determinism`: a module's files are the same bytes each time the toolchain writes them.
//! (Dec 19: two files of Lean's library came out differently from one run to the next.)

use slean_oracle::asked::Cases;
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

pub const USAGE: &str = "  determinism [--toolchain DIR] [--seed N]
      spec 004 FR59: compiles Init/NotationExtra, Std/Sat/AIG/Basic and forty more files of stdlib's Init and Std, from a
      place that N says, twice each with the toolchain DIR (default target/slean-toolchain), each run with a cache
      directory of its own, and fails when a byte of what they write differs (`.olean` and its parts, `.ilean`, `.c`) or
      a file doesn't compile.
";

/// The files whose bytes once differed.
const ALWAYS: [&str; 2] = ["Init/NotationExtra.lean", "Std/Sat/AIG/Basic.lean"];

/// How many others.
const MORE: usize = 40;

/// The files to compile, of `all`.
fn files(all: &[String], seed: u64) -> Vec<String> {
    let mut files = ALWAYS.map(String::from).to_vec();
    let from = all.iter().cycle().skip(seed as usize % all.len().max(1));
    let more = from.take(MORE.min(all.len()));
    files.extend(more.filter(|f| !ALWAYS.contains(&f.as_str())).cloned());
    files
}

/// The names of the files that aren't the same in both directories, or are in one alone.
fn differ(a: &Path, b: &Path) -> Result<Vec<String>, String> {
    let names = |d: &Path| -> Result<Vec<String>, String> {
        let entries = std::fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))?;
        let names = entries.flatten().map(|e| e.file_name());
        Ok(names.map(|n| n.to_string_lossy().into_owned()).collect())
    };
    let mut all = [names(a)?, names(b)?].concat();
    all.sort();
    all.dedup();
    let read = |d: &Path, name: &str| std::fs::read(d.join(name)).ok();
    all.retain(|n| read(a, n).is_none() || read(a, n) != read(b, n));
    Ok(all)
}

/// Compiles `file` of `src` in `dir`, its files going to `dir/out`.
fn compile(lean: &Path, src: &Path, file: &str, dir: &Path) -> Result<(), String> {
    let out = dir.join("out");
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let ran = users_command(lean)
        .arg(format!("--root={}", src.display()))
        .args(["-o", "out/m.olean", "-i", "out/m.ilean", "-c", "out/m.c"])
        .arg(src.join(file))
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .current_dir(dir)
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    if ran.status.success() {
        return Ok(());
    }
    let said = [ran.stdout, ran.stderr].concat();
    let said = String::from_utf8_lossy(&said);
    let first = said.lines().find(|l| l.contains("error")).unwrap_or("");
    Err(format!("{file} doesn't compile ({}): {first}", ran.status))
}

/// Every `.lean` file below `dir`, as `src` has it.
fn sources(src: &Path, dir: &str) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    let mut todo = vec![src.join(dir)];
    while let Some(d) = todo.pop() {
        let entries = std::fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
        for p in entries.flatten().map(|e| e.path()) {
            if p.is_dir() {
                todo.push(p);
            } else if p.extension().is_some_and(|x| x == "lean")
                && let Ok(file) = p.strip_prefix(src)
            {
                found.push(file.to_string_lossy().into_owned());
            }
        }
    }
    found.sort();
    Ok(found)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = crate::util::Args::parse(args, &["toolchain", "seed"])?;
    let root = crate::util::repo_root();
    let own = || root.join("target/slean-toolchain");
    let toolchain: PathBuf = args.value("toolchain").map_or_else(own, Into::into);
    let lean = toolchain.join("bin/lean");
    let lean = lean
        .canonicalize()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    let seed = args.value("seed").unwrap_or("0");
    let seed: u64 = seed.parse().map_err(|e| format!("--seed {seed}: {e}"))?;
    let src = root.join("stdlib/src");
    let all = [sources(&src, "Init")?, sources(&src, "Std")?].concat();
    let files = files(&all, seed);
    let scratch = root.join("target/determinism");
    let _ = std::fs::remove_dir_all(&scratch);
    let runs: Vec<(usize, &str)> = (0..files.len())
        .flat_map(|i| [(i, "a"), (i, "b")])
        .collect();
    let next = AtomicUsize::new(0);
    let worker = || {
        let mut failed = Vec::new();
        while let Some(&(i, side)) = runs.get(next.fetch_add(1, Relaxed)) {
            let dir = scratch.join(i.to_string()).join(side);
            failed.extend(compile(&lean, &src, &files[i], &dir).err());
        }
        failed
    };
    let mut wrong: Vec<String> = slean_base::sync::scope(|s| {
        let workers: Vec<_> = (0..16).map(|_| s.spawn(worker)).collect();
        let done = workers.into_iter().map(|w| w.join());
        done.flat_map(|d| d.unwrap_or_else(|_| vec!["a run panicked".into()]))
            .collect()
    });
    if wrong.is_empty() {
        for (i, file) in files.iter().enumerate() {
            let of = |side: &str| scratch.join(i.to_string()).join(side).join("out");
            let differ = differ(&of("a"), &of("b"))?;
            if !differ.is_empty() {
                wrong.push(format!("{file} ({})", differ.join(", ")));
            }
        }
    }
    let mut key = slean_oracle::hash::KeyBuilder::new("determinism");
    for file in &files {
        key.str(file);
    }
    let mut said = Cases::new(key.finish());
    let file = |wrong: &String| wrong.split(' ').next().unwrap_or_default().to_string();
    said.wrong.extend(wrong.iter().map(file));
    println!("{}", said.line());
    if wrong.is_empty() {
        println!(
            "determinism: ok: {} files, each the same bytes twice",
            files.len()
        );
        return Ok(());
    }
    wrong.sort();
    wrong.dedup();
    let n = wrong.len();
    Err(format!(
        "determinism: {n} of {} files: {}",
        files.len(),
        wrong.join("; ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR59: the files that differed once are always among them, and none is there twice.
    #[test]
    fn the_seed_says_where_the_files_are_from() {
        let mut all: Vec<String> = (0..100).map(|i| format!("Init/F{i}.lean")).collect();
        all[97] = ALWAYS[0].to_string();
        let of = files(&all, 295);
        assert_eq!(of[..3], [ALWAYS[0], ALWAYS[1], "Init/F95.lean"]);
        assert_eq!((of.len(), &*of[of.len() - 1]), (1 + MORE, "Init/F34.lean"));
        assert_eq!(files(&all, 95), of);
        assert_eq!(files(&[], 3), ALWAYS);
    }

    /// spec 004 FR59: two runs differ where a byte does, or where one lacks a file; the same files, nowhere.
    #[test]
    fn a_byte_or_a_missing_file_is_a_difference() {
        let d = std::env::temp_dir().join(format!("xtask-determinism-{}", std::process::id()));
        let (a, b) = (d.join("a"), d.join("b"));
        for dir in [&a, &b] {
            std::fs::create_dir_all(dir).unwrap();
            std::fs::write(dir.join("m.olean"), [1, 2, 3]).unwrap();
            std::fs::write(dir.join("m.ilean"), "{}").unwrap();
        }
        assert_eq!(differ(&a, &b).unwrap(), Vec::<String>::new());
        std::fs::write(b.join("m.olean"), [1, 2, 4]).unwrap();
        std::fs::write(a.join("m.c"), "x").unwrap();
        assert_eq!(differ(&a, &b).unwrap(), ["m.c", "m.olean"]);
        let _ = std::fs::remove_dir_all(&d);
    }
}
