//! Step 128 (spec 031 FR136): each input of each job that slean does itself, changed alone.
//! `tests/lake-inputs/each_input.scenario` is a workspace with a job of each kind, and has a step for each input,
//! those that Lake leaves out of its traces on purpose too. Stock Lake builds it, and slean with packs and with
//! `SLEAN_PACK=0`. After each step they agree about every job: whether it's built again, the command that it runs,
//! the arguments that it writes to a file for that, and what its trace names; and the programs print the same.

use super::{Outcome, REFERENCE, run_in, write};
use slean_oracle::rebuilds::{self, Scenario};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A compiler that isn't there: a build that ran it would fail.
const NO_COMPILER: (&str, &str) = ("LEAN_CC", "no-such-compiler");

/// How what slean tells gcc besides begins, after all else (spec 015 FR80).
const OURS: &str = " -fno-builtin";

/// What slean tells the host's C compiler where stock Lean's own is told where its headers are: to compile for every CPU
/// (spec 015 FR94).
const ANY_CPU: &str = match cfg!(target_arch = "aarch64") {
    true => " -march=armv8-a",
    false => " -march=x86-64",
};

/// The files that slean has no part in, whose traces don't say its build: two objects by a C compiler that the
/// package names, a text that the package writes, and a module's code, whose trace is in a file that has slean's number.
const NOT_BY_SLEAN: [&str; 4] = ["c/own.o", "c/more.o", "c/all.txt", "lib/lean/Post.ir"];

/// What the trace of the object of the module `A` names before the Lean that it's for, where slean's compiler makes it
/// of code in packs (spec 017 FR64): the module, what its imports show (Lean's Lake has a trace of that from v4.36.0
/// on), its C for the order of its initializers, and all of its imports.
const OF_AN_OBJECT: &[&str] = match slean_base::lean_release::MINOR < 36 {
    true => &[
        "A:importAllArts",
        "<ws>/.lake/build/lib/lean/A.slean",
        "A:c",
        "A transitive imports (legacy)",
    ],
    false => &[
        "A:importAllArts",
        "<ws>/.lake/build/lib/lean/A.slean",
        "imports (leanir)",
        "A.B transitive imports (all)",
        "A.B:importAllArts",
        "A:c",
        "A transitive imports (legacy)",
    ],
};

/// The programs that the scenario builds.
const PROGRAMS: [&str; 3] = ["bin/app", "bin/loud", "c/prog"];

/// The text that it writes of the files of a folder.
const OF_A_FOLDER: &str = "c/all.txt";

/// What one side shows after a build. The workspace is `<ws>` in it.
#[derive(Default)]
struct Seen {
    /// What was built, and the command of each, with the arguments that it gets in a file, up to those of Lean's
    /// own library.
    built: BTreeMap<String, String>,
    /// What each native file's trace names, by the trace's file: the captions, each with its hash.
    traces: BTreeMap<String, Vec<(String, String)>>,
    /// The bytes of each native file and C file that a trace names.
    contents: BTreeMap<String, Vec<u8>>,
    /// What each program prints, and [`OF_A_FOLDER`]'s text.
    printed: BTreeMap<String, String>,
}

impl Seen {
    /// The hash that the trace `file` has of the file `name`, and that one's bytes.
    fn named(&self, file: &str, name: &str) -> Option<(&String, &Vec<u8>)> {
        let (_, hash) = self.traces.get(file)?.iter().find(|(c, _)| c == name)?;
        Some((hash, self.contents.get(name)?))
    }
}

/// Whether `caption` is a file whose hash is that of its bytes: not a module's, which slean's pack stands for.
fn is_plain_file(caption: &str) -> bool {
    const ENDINGS: [&str; 8] = ["c", "h", "o", "a", "so", "dylib", "export", "noexport"];
    let of = Path::new(caption).extension();
    caption.starts_with("<ws>/") && of.is_some_and(|of| ENDINGS.iter().any(|e| of == *e))
}

/// The captions of a trace's inputs with their hashes, those of a mixed one below its own.
fn captions(inputs: &serde_json::Value, ws: &str, out: &mut Vec<(String, String)>) {
    for i in inputs.as_array().into_iter().flatten() {
        let caption = i[0].as_str().unwrap_or("?").replace(ws, "<ws>");
        out.push((caption, i[1].as_str().unwrap_or("").to_string()));
        captions(&i[1], ws, out);
    }
}

struct Side<'a> {
    ws: PathBuf,
    lake: &'a Path,
    env: Vec<(&'a str, &'a str)>,
}

impl Side<'_> {
    /// The command `command`, with what's in the file that it reads arguments from.
    fn with_arguments(&self, command: &str) -> Result<String, String> {
        let Some((_, file)) = command.rsplit_once(" @") else {
            return Ok(command.to_string());
        };
        let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
        // (what follows are the runtime libraries, which aren't stock Lean's: DIFFERENCES.md)
        let own = |l: &str| l.contains("/lib/lean\"");
        // (nor what slean tells the host's compiler where that has an `lld`: DIFFERENCES.md)
        let by_lld = |l: &&str| *l == "\"-fuse-ld=lld\"";
        let told = text.lines().take_while(|l| !own(l)).skip_while(by_lld);
        let told: Vec<&str> = told.collect();
        Ok(format!("{command}\n  {}", told.join("\n  ")))
    }

    /// What's there after `line`, with `env` besides.
    fn seen(&self, line: &str, env: &[(&str, &str)]) -> Result<Seen, String> {
        let words: Vec<&str> = line.split_whitespace().skip(1).collect();
        let env = [&self.env, env].concat();
        let Outcome { code, out, err } = run_in(&self.ws, self.lake, &words, &env)?;
        if code != 0 {
            return Err(format!("`{line}`: exit {code}\n{out}{err}"));
        }
        let ws = self.ws.to_string_lossy();
        let mut seen = Seen::default();
        let mut job = None;
        for l in out.lines() {
            if let Some(command) = l.strip_prefix("trace: .> ") {
                if let Some(job) = &job {
                    let command = self.with_arguments(command)?;
                    let command = command.split_once(OURS).map_or(&*command, |(c, _)| c);
                    let command = command.replacen(ANY_CPU, "", 1).replace(&*ws, "<ws>");
                    seen.built.insert(String::clone(job), command);
                }
            } else if let Some((_, title)) = l.split_once("] ") {
                // (`ℹ [3/8] Built A:c.o (57ms)`)
                let title = title.rsplit_once(" (").map_or(title, |(t, _)| t);
                job = title.strip_prefix("Built ").map(str::to_string);
                seen.built
                    .extend(job.iter().map(|j| (j.clone(), String::new())));
            }
        }
        let build = self.ws.join(".lake/build");
        let mut files = super::tree_bytes(&build);
        for (at, r) in slean_pack::lake_traces::records_under(&build) {
            let rel = at.strip_prefix(&build).unwrap_or(&at);
            files.insert(rel.display().to_string(), r.data);
        }
        for (name, bytes) in &files {
            let Some(of) = name.strip_suffix(".trace").map(Path::new) else {
                continue;
            };
            // (a module's own trace isn't one of these: `lib/lean/A.trace`)
            if of.starts_with("lib") && of.extension().is_none() {
                continue;
            }
            let trace: serde_json::Value =
                serde_json::from_slice(bytes).map_err(|e| format!("{name}: {e}"))?;
            let mut all = Vec::new();
            captions(&trace["inputs"], &ws, &mut all);
            for (file, _) in all.iter().filter(|(c, _)| is_plain_file(c)) {
                if let Ok(b) = std::fs::read(file.replace("<ws>", &ws)) {
                    seen.contents.insert(file.clone(), b);
                }
            }
            seen.traces.insert(name.clone(), all);
        }
        for program in PROGRAMS {
            let at = build.join(format!("{program}{}", std::env::consts::EXE_SUFFIX));
            let o = std::process::Command::new(&at).output();
            let o = o.map_err(|e| format!("{}: {e}", at.display()))?;
            let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
            seen.printed.insert(program.to_string(), said);
        }
        let at = build.join(OF_A_FOLDER);
        let text = std::fs::read_to_string(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        let text = text.replace(&*ws, "<ws>");
        seen.printed.insert(OF_A_FOLDER.to_string(), text);
        Ok(seen)
    }

    /// The workspace built, again after each step's edits, and once more with a compiler that isn't there.
    fn run(&self, scenario: &Scenario) -> Result<Vec<Seen>, String> {
        let _ = std::fs::remove_dir_all(&self.ws);
        let line = scenario.runs.first().ok_or("no `--! run`")?;
        write(&self.ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        for (path, text) in &scenario.files {
            write(&self.ws.join(path), text)?;
        }
        let mut all = vec![self.seen(line, &[])?];
        for step in &scenario.steps {
            for (path, text) in &step.writes {
                write(&self.ws.join(path), text)?;
            }
            for path in &step.deletes {
                let gone = std::fs::remove_file(self.ws.join(path));
                gone.map_err(|e| format!("{path}: {e}"))?;
            }
            let seen = self.seen(line, &[]);
            all.push(seen.map_err(|e| format!("{}: {e}", step.title))?);
        }
        all.push(self.seen(line, &[NO_COMPILER])?);
        Ok(all)
    }
}

/// What's wrong with `ours` after a build that stock Lake left as `stock`, `before` being what slean had left by the
/// build before. `packs`: modules are held in packs, and slean's compiler makes their objects.
fn differences(ours: &Seen, stock: &Seen, before: Option<&Seen>, packs: bool) -> Vec<String> {
    let mut wrong = Vec::new();
    // spec 017 FR64: a module's object is made of its code. Its record lies with the module, so that it's made again
    // with it; and it comes out the same where that code is, so that nothing is linked again.
    let own_object = |job: &str| packs && job.contains(":c.o");
    for job in ours.built.keys().filter(|j| !stock.built.contains_key(*j)) {
        if stock.built.is_empty() || !own_object(job) {
            wrong.push(format!("built {job}, which stock Lake doesn't"));
        }
    }
    for (job, theirs) in &stock.built {
        // (`lean`'s own commands name packs)
        let of_lean = theirs.starts_with("LEAN_PATH=");
        match ours.built.get(job) {
            None if !packs => wrong.push(format!("didn't build {job}, which stock Lake does")),
            Some(own) if own != theirs && !own_object(job) && !of_lean => {
                wrong.push(format!("{job} ran\n  {own}\n  stock's: {theirs}"));
            }
            _ => {}
        }
    }
    for (program, theirs) in &stock.printed {
        let own = &ours.printed[program];
        if own != theirs {
            wrong.push(format!("{program}: {own:?}, stock's {theirs:?}"));
        }
    }
    // Every trace names what stock's does, in its order, and slean's build at the end. (`<nil>` is what an
    // `extern_lib`'s job gives, a file too; a module's own files are its pack.)
    let lines = |all: &[(String, String)]| -> Vec<String> {
        let own = |c: &str| packs && (c.ends_with(".slean") || c.contains(".olean"));
        let line = |(c, h): &(String, String)| match c.starts_with("<ws>/") || c == "<nil>" {
            true => c.clone(),
            false => format!("{c} {h}"),
        };
        all.iter().filter(|(c, _)| !own(c)).map(line).collect()
    };
    for (file, theirs) in &stock.traces {
        let name = file.strip_suffix(".trace").unwrap_or(file);
        let Some(own) = ours.traces.get(file) else {
            // (that of a module's code goes with its pack once `lean` compiles the module itself; stock's stays)
            if !(packs && name.ends_with(".ir")) {
                wrong.push(format!("no {file}"));
            }
            continue;
        };
        let (mut own, theirs) = (lines(own), lines(theirs));
        let by_slean = own.pop_if(|l| l.starts_with("slean: ")).is_some();
        if by_slean == NOT_BY_SLEAN.contains(&name) {
            wrong.push(format!("{file}: slean's build is in it: {by_slean}"));
        }
        // (that of a module's object names what slean makes it of, and what stock's has beside the C)
        let of_c = |l: &String| l.contains("<ws>/") || l.contains(":c");
        let same = match packs && file.contains(".c.o") {
            true => theirs.iter().all(|l| of_c(l) || own.contains(l)),
            false => own == theirs,
        };
        if packs && name == "ir/A.c.o.export" {
            let named = ours.traces[file].iter().map(|(c, _)| c.as_str());
            let named: Vec<&str> = named.take_while(|c| !c.starts_with("Lean ")).collect();
            if named != OF_AN_OBJECT {
                wrong.push(format!("{file} names {named:?}"));
            }
        }
        if !same {
            let [own, theirs] = [own, theirs].map(|l| l.join("\n  "));
            wrong.push(format!("{file} names\n  {own}\n  stock's: {theirs}"));
        }
    }
    // Nothing is left that was made of a file as it was before.
    for (file, all) in &ours.traces {
        for (name, hash) in all.iter().filter(|(c, _)| is_plain_file(c)) {
            if let Some((h, bytes)) = before.and_then(|b| b.named(file, name))
                && h == hash
                && ours.contents.get(name).is_some_and(|b| b != bytes)
            {
                wrong.push(format!("{file} names {name} as it was before"));
            }
        }
    }
    wrong
}

/// What's wrong, after which step.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let at = crate::util::repo_root().join("tests/lake-inputs/each_input.scenario");
    let text = std::fs::read_to_string(&at).map_err(|e| format!("{}: {e}", at.display()))?;
    let scenario = rebuilds::parse(&text)?;
    let side = |name: &str, more: &[(&'static str, &'static str)]| {
        let ws = scratch.join(name);
        let env = [&[sysroot], more].concat();
        let side = Side { ws, lake, env };
        side.run(&scenario).map_err(|e| format!("{name}: {e}"))
    };
    let (stock, packs, oleans) = slean_base::sync::scope(|s| {
        let sides = [
            ("stock", &[REFERENCE][..]),
            ("packs", &[]),
            ("oleans", &[("SLEAN_PACK", "0")]),
        ];
        let [stock, packs, oleans] = sides.map(|(name, env)| s.spawn(move || side(name, env)));
        let end = |t: slean_base::thread::ScopedJoinHandle<'_, Result<Vec<Seen>, String>>| {
            t.join().unwrap_or_else(|_| Err("it panicked".to_string()))
        };
        (end(stock), end(packs), end(oleans))
    });
    let (stock, packs, oleans) = (stock?, packs?, oleans?);
    let titles = scenario.steps.iter().map(|s| s.title.as_str());
    let titles = std::iter::once("the first build")
        .chain(titles)
        .chain(["which compiler Lean's is, which builds nothing"]);
    let mut wrong = Vec::new();
    for (i, title) in titles.enumerate() {
        // (a step that says otherwise than it does tests nothing)
        if title.ends_with("nothing") != stock[i].built.is_empty() {
            let built: Vec<&String> = stock[i].built.keys().collect();
            wrong.push(format!("{title}: stock Lake builds {built:?}"));
        }
        for (name, side) in [("packs", &packs), ("`.olean` files", &oleans)] {
            let before = i.checked_sub(1).map(|i| &side[i]);
            let all = differences(&side[i], &stock[i], before, name == "packs");
            wrong.extend(all.into_iter().map(|d| format!("{name}, {title}: {d}")));
        }
    }
    Ok(wrong)
}
