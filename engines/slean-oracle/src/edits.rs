//! Edit replay (the incremental build track's B2 gate): random sequences of source edits on a
//! Lake project, each followed by an incremental build and a clean build of the same sources in
//! the same directory, whose outputs must be identical: every file of `.lake/build` byte for
//! byte (`.olean` parts, `.ilean`, `.ir`, C, hashes; not Lake's `.trace` and `.log.json`
//! files, which record times) and the build's messages (without Lake's progress lines and
//! build times). The slean side builds with `slean build`, the reference side with Lake, whose
//! own incremental builds are the positive control.
//!
//! Edits: add a declaration, edit its proof, edit its statement, delete it, use it from an
//! importing module, insert blank lines (every later position moves), add an `open`, add an
//! instance, reverse the imports of a file, rename a module (and its imports everywhere).

use crate::corpus::{Ctx, Item, ItemResult, Mode, Status};
use crate::fetch;
use crate::process::{self, Exit, Spec, Usage};
use crate::slean;
use crate::toolchain;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

#[derive(Clone, Debug)]
pub struct EditsTask {
    /// The Lake project (its sources are copied; `.lake` and `.git` are not).
    pub project: PathBuf,
    /// The Lean library directory of the modules edited, relative to the project, and its
    /// module prefix (`LakeParallel` for `LakeParallel/A3.lean` = `LakeParallel.A3`).
    pub library: String,
    /// The modules edits may touch (all of the library's when empty).
    pub editable: Vec<String>,
    /// The build target (`+Mathlib.Order.Basic`), or the default targets.
    pub target: Option<String>,
    /// Built dependencies (`.lake/packages`), linked into every copy.
    pub packages: Option<PathBuf>,
    /// Extra environment of the builds (`CI=1` for Mathlib, whose cache is built with it).
    pub env: Vec<(String, String)>,
    /// Hand-written edits known to make sense on this project (each applied, then reverted).
    pub scripted: Vec<ScriptedEdit>,
    pub kind: EditsKind,
    pub timeout: Duration,
}

/// Replaces `find` by `replace` in `module` (and back when applied again).
#[derive(Clone, Debug)]
pub struct ScriptedEdit {
    pub module: String,
    pub find: String,
    pub replace: String,
    pub what: String,
}

#[derive(Clone, Copy, Debug)]
pub enum EditsKind {
    /// `steps` random edits from `seed`, each followed by an incremental and a clean build.
    Replay { seed: u64, steps: usize },
    /// Two clean builds, with one thread and with the default number, compared.
    Determinism,
}

/// A small deterministic generator (xorshift64*), so that a sequence is reproduced exactly from
/// its seed.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// The edit sequence's own declarations, to edit and delete them later.
#[derive(Default)]
struct State {
    /// Added theorems: name → module.
    added: BTreeMap<String, String>,
    counter: usize,
    /// Scripted edits applied and not undone.
    scripted_applied: std::collections::BTreeSet<usize>,
    /// Renamed modules: original name → current name, and the current names.
    renames: BTreeMap<String, String>,
    renamed: std::collections::BTreeSet<String>,
}

/// The modules of the library: module name → file (relative to the project).
fn modules(dir: &Path, library: &str) -> Result<BTreeMap<String, PathBuf>, String> {
    let mut files = vec![];
    fetch::files_under(dir, Path::new(library), &[".lake"], &mut files)?;
    let mut out = BTreeMap::new();
    for f in files {
        if f.extension().is_some_and(|e| e == "lean") {
            let m = f.with_extension("").to_string_lossy().replace('/', ".");
            out.insert(m, f);
        }
    }
    Ok(out)
}

/// Whether a line is an import (`import M`, `public import M`, `meta import M`, …).
fn is_import_line(l: &str) -> bool {
    let words: Vec<&str> = l.split_whitespace().collect();
    words.len() >= 2
        && words[words.len() - 2] == "import"
        && words[..words.len() - 2]
            .iter()
            .all(|w| matches!(*w, "public" | "meta" | "private"))
}

fn imports_of(text: &str) -> Vec<String> {
    text.lines()
        .filter(|l| is_import_line(l))
        .filter_map(|l| l.split_whitespace().last())
        .map(|m| m.to_string())
        .collect()
}

/// The index of the first line after the header (imports, `module`, `prelude`).
fn after_header(lines: &[&str]) -> usize {
    let mut k = 0;
    for (i, l) in lines.iter().enumerate() {
        let t = l.trim();
        if is_import_line(t) || t == "module" || t == "prelude" {
            k = i + 1;
        }
    }
    k
}

/// Applies one random edit to the project in `dir` and describes it.
fn edit(dir: &Path, t: &EditsTask, rng: &mut Rng, st: &mut State) -> Result<String, String> {
    let library = t.library.as_str();
    let mods = modules(dir, library)?;
    let names: Vec<&String> = mods
        .keys()
        .filter(|m| t.editable.is_empty() || t.editable.contains(m) || st.renamed.contains(*m))
        .collect();
    if names.is_empty() {
        return Err(format!("no editable modules under {library}/"));
    }
    let read = |m: &str| -> Result<String, String> {
        let p = dir.join(&mods[m]);
        std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))
    };
    let write = |m: &str, text: &str| -> Result<(), String> {
        let p = dir.join(&mods[m]);
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
    };
    // A scripted edit, a fifth of the time when the project has some.
    if !t.scripted.is_empty() && rng.below(5) == 0 {
        let k = rng.below(t.scripted.len());
        let s = &t.scripted[k];
        let module = st
            .renames
            .get(&s.module)
            .cloned()
            .unwrap_or_else(|| s.module.clone());
        let text = read(&module)?;
        let undo = st.scripted_applied.contains(&k);
        let (from, to) = if undo {
            (&s.replace, &s.find)
        } else {
            (&s.find, &s.replace)
        };
        if !text.contains(from.as_str()) {
            return Err(format!(
                "the scripted edit `{}` does not apply to {module}: {from:?} not found",
                s.what
            ));
        }
        write(&module, &text.replacen(from.as_str(), to, 1))?;
        if undo {
            st.scripted_applied.remove(&k);
            return Ok(format!("undo: {} ({module})", s.what));
        }
        st.scripted_applied.insert(k);
        return Ok(format!("{} ({module})", s.what));
    }
    // Kinds that need an added declaration fall back to adding one.
    let kind = rng.below(11);
    let has_added = !st.added.is_empty();
    match (kind, has_added) {
        (1, true) | (2, true) | (3, true) | (4, true) => {
            let keys: Vec<String> = st.added.keys().cloned().collect();
            let name = keys[rng.below(keys.len())].clone();
            let module = st.added[&name].clone();
            let text = read(&module)?;
            let line = text
                .lines()
                .find(|l| l.starts_with(&format!("theorem {name} ")))
                .ok_or_else(|| format!("{name} vanished from {module}"))?
                .to_string();
            match kind {
                1 => {
                    let new = if line.contains(":= trivial") {
                        line.replace(":= trivial", ":= True.intro")
                    } else {
                        line.replace(":= True.intro", ":= trivial")
                    };
                    write(&module, &text.replace(&line, &new))?;
                    Ok(format!("edit the proof of {name} in {module}"))
                }
                2 => {
                    let new = format!("theorem {name} : True ∧ True := ⟨trivial, trivial⟩");
                    write(&module, &text.replace(&line, &new))?;
                    Ok(format!("edit the statement of {name} in {module}"))
                }
                3 => {
                    write(&module, &text.replace(&format!("{line}\n"), ""))?;
                    st.added.remove(&name);
                    Ok(format!("delete {name} from {module}"))
                }
                _ => {
                    // Use it from a module that imports its module (directly).
                    let users: Vec<&String> = names
                        .iter()
                        .copied()
                        .filter(|m| read(m).is_ok_and(|t| imports_of(&t).contains(&module)))
                        .collect();
                    if users.is_empty() {
                        return Ok(format!(
                            "(no module imports {module}; nothing to use {name} from)"
                        ));
                    }
                    let user = users[rng.below(users.len())].clone();
                    st.counter += 1;
                    let use_name = format!("slean_use_{}", st.counter);
                    let mut t = read(&user)?;
                    if !t.ends_with('\n') {
                        t.push('\n');
                    }
                    // Reads the theorem whatever its statement became; breaks when it is deleted.
                    t.push_str(&format!(
                        "theorem {use_name} : True := by\n  have := @{name}\n  trivial\n"
                    ));
                    write(&user, &t)?;
                    Ok(format!("use {name} from {user} ({use_name})"))
                }
            }
        }
        (5, _) => {
            let m = names[rng.below(names.len())].clone();
            let text = read(&m)?;
            let lines: Vec<&str> = text.lines().collect();
            let k = after_header(&lines);
            let mut out: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
            for _ in 0..3 {
                out.insert(k, String::new());
            }
            write(&m, &(out.join("\n") + "\n"))?;
            Ok(format!("insert 3 blank lines after the header of {m}"))
        }
        (6, _) => {
            let m = names[rng.below(names.len())].clone();
            let text = read(&m)?;
            let lines: Vec<&str> = text.lines().collect();
            let k = after_header(&lines);
            let mut out: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
            out.insert(k, "open Nat".to_string());
            write(&m, &(out.join("\n") + "\n"))?;
            Ok(format!("add `open Nat` to {m}"))
        }
        (7, _) => {
            let m = names[rng.below(names.len())].clone();
            st.counter += 1;
            let mut t = read(&m)?;
            if !t.ends_with('\n') {
                t.push('\n');
            }
            t.push_str(&format!(
                "instance slean_inst_{} : Inhabited Nat := ⟨{}⟩\n",
                st.counter, st.counter
            ));
            write(&m, &t)?;
            Ok(format!("add an Inhabited Nat instance to {m}"))
        }
        (8, _) => {
            let with_imports: Vec<&String> = names
                .iter()
                .copied()
                .filter(|m| read(m).is_ok_and(|t| imports_of(&t).len() >= 2))
                .collect();
            if with_imports.is_empty() {
                return Ok("(no module has two imports to reorder)".into());
            }
            let m = with_imports[rng.below(with_imports.len())].clone();
            let text = read(&m)?;
            let lines: Vec<&str> = text.lines().collect();
            let idx: Vec<usize> = (0..lines.len())
                .filter(|&i| is_import_line(lines[i]))
                .collect();
            let mut out: Vec<String> = lines.iter().map(|s| s.to_string()).collect();
            let rev: Vec<String> = idx.iter().rev().map(|&i| lines[i].to_string()).collect();
            for (j, &i) in idx.iter().enumerate() {
                out[i] = rev[j].clone();
            }
            write(&m, &(out.join("\n") + "\n"))?;
            Ok(format!("reverse the imports of {m}"))
        }
        (9, _) => {
            // Rename a module that is neither the library's root nor the build target, and
            // every import of it (`import`, `public import`, `meta import`, …).
            let target_module = t
                .target
                .as_deref()
                .map(|s| s.trim_start_matches('+'))
                .unwrap_or("");
            let candidates: Vec<&String> = names
                .iter()
                .copied()
                .filter(|m| m.as_str() != library && m.contains('.') && m.as_str() != target_module)
                .collect();
            if candidates.is_empty() {
                return Ok("(no module to rename)".into());
            }
            let old = candidates[rng.below(candidates.len())].clone();
            st.counter += 1;
            let new = format!("{old}R{}", st.counter);
            let old_path = dir.join(&mods[&old]);
            let new_path =
                old_path.with_file_name(format!("{}.lean", new.rsplit('.').next().unwrap()));
            std::fs::rename(&old_path, &new_path).map_err(|e| e.to_string())?;
            for f in modules(dir, library)?.into_values() {
                let p = dir.join(&f);
                let text = std::fs::read_to_string(&p).map_err(|e| e.to_string())?;
                if !text.contains(old.as_str()) {
                    continue;
                }
                let lines: Vec<String> = text
                    .lines()
                    .map(|l| {
                        let words: Vec<&str> = l.split_whitespace().collect();
                        if words.len() >= 2
                            && words.last() == Some(&old.as_str())
                            && words[words.len() - 2] == "import"
                        {
                            l.replace(old.as_str(), &new)
                        } else {
                            l.to_string()
                        }
                    })
                    .collect();
                let nt = lines.join("\n") + if text.ends_with('\n') { "\n" } else { "" };
                if nt != text {
                    std::fs::write(&p, nt).map_err(|e| e.to_string())?;
                }
            }
            for v in st.added.values_mut() {
                if *v == old {
                    *v = new.clone();
                }
            }
            for v in st.renames.values_mut() {
                if *v == old {
                    *v = new.clone();
                }
            }
            if !st.renames.values().any(|v| *v == new) {
                st.renames.insert(old.clone(), new.clone());
            }
            st.renamed.remove(&old);
            st.renamed.insert(new.clone());
            Ok(format!("rename {old} to {new}"))
        }
        (10, _) => {
            // The shift test: a blank line and a command with no effect before every
            // declaration of a module, so that every position moves by a different amount.
            let m = names[rng.below(names.len())].clone();
            let text = read(&m)?;
            let starts = [
                "theorem ",
                "def ",
                "lemma ",
                "instance ",
                "example ",
                "abbrev ",
                "structure ",
                "inductive ",
                "class ",
            ];
            let mut out = String::new();
            let mut n = 0;
            for l in text.lines() {
                if starts.iter().any(|s| l.starts_with(s)) {
                    out.push_str("\nsection\nend\n");
                    n += 1;
                }
                out.push_str(l);
                out.push('\n');
            }
            write(&m, &out)?;
            Ok(format!("shift the {n} declarations of {m}"))
        }
        _ => {
            let m = names[rng.below(names.len())].clone();
            st.counter += 1;
            let name = format!("slean_edit_{}", st.counter);
            let mut t = read(&m)?;
            if !t.ends_with('\n') {
                t.push('\n');
            }
            t.push_str(&format!("theorem {name} : True := trivial\n"));
            write(&m, &t)?;
            st.added.insert(name.clone(), m.clone());
            Ok(format!("add {name} to {m}"))
        }
    }
}

/// Whether a line is `slean build`'s closing summary (`42 modules: 38 up to date, 4 built, 0
/// failed (13.193 s, …)`), which reports times and counts of work done, not messages.
fn slean_build_summary(l: &str) -> bool {
    let Some((n, rest)) = l.split_once(" modules: ") else {
        return false;
    };
    n.chars().all(|c| c.is_ascii_digit())
        && rest.contains(" up to date, ")
        && rest.contains(" built, ")
        && rest.contains(" failed (")
}

/// The messages of a build log: Lake's progress lines, `slean build`'s summary and build times
/// dropped, sorted.
pub fn build_messages(log: &str) -> Vec<String> {
    let mut out: Vec<String> = log
        .lines()
        .map(|l| l.trim_end())
        .filter(|l| {
            !(l.starts_with('✔')
                || l.starts_with('⚠')
                || l.starts_with('✖')
                || l.starts_with('⣿')
                || l.starts_with("Build completed")
                || l.starts_with("Some required targets logged failures")
                || slean_build_summary(l)
                || l.trim().is_empty())
        })
        .map(|l| l.to_string())
        .collect();
    out.sort();
    out
}

/// The files of a build directory that must be equal, with their contents' hashes.
fn artifacts(dir: &Path) -> Result<BTreeMap<PathBuf, crate::hash::H>, String> {
    let mut files = vec![];
    if dir.is_dir() {
        fetch::files_under(dir, Path::new(""), &[], &mut files)?;
    }
    let mut out = BTreeMap::new();
    for f in files {
        let name = f.to_string_lossy();
        if name.ends_with(".trace") || name.ends_with(".log.json") {
            continue;
        }
        let path = dir.join(&f);
        // A module's `.slean` holds what Lake writes to a `.trace` beside stock's files.
        let hash = if name.ends_with(".slean") {
            let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            crate::hash::bytes(&slean_pack::lake_traces::without_lake_records(&bytes))
        } else {
            crate::hash::file(&path)?
        };
        out.insert(f.clone(), hash);
    }
    Ok(out)
}

/// What differs between two builds (`first` is the incremental one in a replay): files whose
/// contents differ, files only in the second build, and the number of files only in the first.
/// Files only in an incremental build are left over from earlier builds (outputs of a module
/// since renamed, or of a module that no longer builds): Lake does not delete them either, so
/// they are counted, not compared.
fn differences(
    first: &BTreeMap<PathBuf, crate::hash::H>,
    second: &BTreeMap<PathBuf, crate::hash::H>,
) -> (Vec<PathBuf>, Vec<PathBuf>, usize) {
    let (mut differ, mut only_second) = (vec![], vec![]);
    let mut stale = 0;
    for (k, a) in first {
        match second.get(k) {
            Some(b) if a == b => {}
            Some(_) => differ.push(k.clone()),
            None => stale += 1,
        }
    }
    for k in second.keys() {
        if !first.contains_key(k) {
            only_second.push(k.clone());
        }
    }
    (differ, only_second, stale)
}

struct Outcome {
    ok: bool,
    detail: String,
    declined: Option<String>,
    usage: Usage,
}

/// The `LEAN_PATH` of a Lake project whose build directory is `build`: its own `lib/lean`, then
/// those of its packages.
fn project_lean_path(project: &Path, build: &Path) -> Result<std::ffi::OsString, String> {
    let mut dirs = vec![build.join("lib").join("lean")];
    if let Ok(entries) = std::fs::read_dir(project.join(".lake").join("packages")) {
        let mut pkgs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| {
                e.path()
                    .join(".lake")
                    .join("build")
                    .join("lib")
                    .join("lean")
            })
            .filter(|p| p.is_dir())
            .collect();
        pkgs.sort();
        dirs.extend(pkgs);
    }
    std::env::join_paths(dirs).map_err(|e| e.to_string())
}

/// The declarations of a module whose `.olean` differs between two builds of a project: the
/// module exported with the reference's `leanexport` from each build (imports resolved in the
/// same build), compared declaration by declaration.
fn olean_declarations_diff(
    ctx: &Ctx,
    project: &Path,
    builds: (&Path, &Path),
    names: (&str, &str),
    olean: &Path,
) -> Result<String, String> {
    let module = olean
        .strip_prefix("lib/lean")
        .map_err(|_| format!("{} is not under lib/lean", olean.display()))?
        .with_extension("")
        .to_string_lossy()
        .replace('/', ".");
    let tmp = ctx.work.join("tmp");
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let key = crate::hash::bytes(format!("{}{module}", project.display()).as_bytes()).hex();
    let mut exports = vec![];
    for (build, name) in [(builds.0, names.0), (builds.1, names.1)] {
        let out = tmp.join(format!("edits-{}-{name}.ndjson", &key[..16]));
        let log = tmp.join(format!("edits-{}-{name}.log", &key[..16]));
        let o = process::run_split(
            &ctx.reference
                .spec("leanexport", project)
                .arg(&module)
                .env("LEAN_PATH", project_lean_path(project, build)?)
                .timeout(Duration::from_secs(1800)),
            &out,
            &log,
        )?;
        if o.exit != Exit::Code(0) {
            return Ok(format!(
                "{module}: leanexport failed on the {name} build ({}): {}",
                o.exit,
                process::tail(&log, 5)
            ));
        }
        exports.push(crate::export::Export::read(&out)?);
        let _ = std::fs::remove_file(&out);
    }
    let c = crate::export::compare(&exports[0], &exports[1], 10);
    Ok(format!(
        "{module} ({} = reference side, {} = other side): {}",
        names.0,
        names.1,
        crate::corpus::describe_comparison(&c)
    ))
}

/// Compares two build directories of the Lake project `project` (`cargo xtask oracle
/// diff-builds`): every file but Lake's `.trace` and `.log.json` files, and the declarations of
/// differing `.olean` files. Returns the differences (none when equal).
pub fn compare_build_dirs(
    ctx: &Ctx,
    project: &Path,
    a: &Path,
    b: &Path,
) -> Result<Vec<String>, String> {
    let (differ, only_b, only_a) = differences(&artifacts(a)?, &artifacts(b)?);
    let mut out: Vec<String> = differ
        .iter()
        .map(|p| format!("{} differs", p.display()))
        .chain(
            only_b
                .iter()
                .map(|p| format!("{} only in {}", p.display(), b.display())),
        )
        .collect();
    if only_a > 0 {
        out.push(format!("{only_a} file(s) only in {}", a.display()));
    }
    for o in differ
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "olean"))
        .take(10)
    {
        out.push(olean_declarations_diff(
            ctx,
            project,
            (a, b),
            ("first", "second"),
            o,
        )?);
    }
    Ok(out)
}

/// Compares two builds of the same sources in the same directory `project`: their exit codes,
/// messages and build directories (the first build's directory was moved aside), and explains
/// differing `.olean` files declaration by declaration.
fn compare_builds(
    ctx: &Ctx,
    project: &Path,
    names: (&str, &str),
    left: (Exit, &str, &Path),
    right: (Exit, &str, &Path),
) -> Result<(Vec<String>, usize), String> {
    let mut problems = vec![];
    if left.0 != right.0 {
        problems.push(format!(
            "the {} build ends with {}, the {} build with {}",
            names.0, left.0, names.1, right.0
        ));
    }
    let (ml, mr) = (build_messages(left.1), build_messages(right.1));
    if !crate::normalize::same_messages(&ml.join("\n"), &mr.join("\n")) {
        problems.push(format!(
            "messages differ (- {}, + {}):\n{}",
            names.0,
            names.1,
            crate::normalize::line_diff(&ml.join("\n"), &mr.join("\n"), 30)
        ));
    }
    let (differ, only_right, stale) = differences(&artifacts(left.2)?, &artifacts(right.2)?);
    if !differ.is_empty() || !only_right.is_empty() {
        let mut d: Vec<String> = differ
            .iter()
            .map(|p| format!("{} differs", p.display()))
            .chain(
                only_right
                    .iter()
                    .map(|p| format!("{} only in the {} build", p.display(), names.1)),
            )
            .collect();
        if d.len() > 15 {
            let n = d.len() - 15;
            d.truncate(15);
            d.push(format!("… and {n} more"));
        }
        problems.push(format!("build outputs differ: {}", d.join("; ")));
        for o in differ
            .iter()
            .filter(|p| p.extension().is_some_and(|e| e == "olean"))
            .take(3)
        {
            problems.push(olean_declarations_diff(
                ctx,
                project,
                (left.2, right.2),
                names,
                o,
            )?);
        }
    }
    Ok((problems, stale))
}

fn run_sequence(
    ctx: &Ctx,
    item: &Item,
    t: &EditsTask,
    slean_side: bool,
) -> Result<Outcome, String> {
    let side = if slean_side { "slean" } else { "reference" };
    let safe: String = item
        .id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let dir = ctx.work.join("edits").join(side).join(safe);
    fetch::remove_tree(&dir)?;
    fetch::copy_tree(&t.project, &dir, &[".lake", ".git"])?;
    if let Some(p) = &t.packages {
        std::fs::create_dir_all(dir.join(".lake")).map_err(|e| e.to_string())?;
        crate::fetch::symlink_any(p, &dir.join(".lake").join("packages"))
            .map_err(|e| format!("linking {}: {e}", p.display()))?;
    }
    let logs = ctx
        .logs
        .join("edits")
        .join(side)
        .join(item.id.replace('/', "_"));
    std::fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    // A project without a manifest gets one first (Lake writes it, with two info messages, on
    // the first build of a fresh copy: workspace setup, not build output).
    if !dir.join("lake-manifest.json").exists() {
        process::run_checked(
            &ctx.reference
                .spec("lake", &dir)
                .arg("update")
                .timeout(Duration::from_secs(600)),
            &logs.join("lake-update.log"),
            "lake update (writing the manifest)",
        )?;
    }
    // `one_thread`: one module at a time (each one's `lean` runs on every processor all the same).
    let build_spec = |one_thread: bool| -> Spec {
        let spec = match (&ctx.slean, slean_side) {
            (Some(sl), true) => {
                let s = sl
                    .apply(toolchain::clean_env(Spec::new(&sl.bin, &dir)))
                    .arg("build")
                    .env("PATH", ctx.reference.path_var());
                if one_thread { s.arg("-j").arg("1") } else { s }
            }
            _ => ctx.reference.spec("lake", &dir).arg("build"),
        };
        let mut spec = match &t.target {
            Some(target) => spec.arg(target),
            None => spec,
        };
        for (k, v) in &t.env {
            spec = spec.env(k, v);
        }
        let spec = if one_thread {
            spec.env("LEAN_NUM_THREADS", "1")
        } else {
            spec
        };
        spec.timeout(t.timeout)
    };
    let mut total = Usage {
        wall_s: 0.0,
        user_s: 0.0,
        sys_s: 0.0,
        max_rss_kb: 0,
        major_faults: 0,
        instructions: None,
        cycles: None,
        load1: None,
        pss_anon_kb: None,
    };
    let mut build = |name: &str, one_thread: bool| -> Result<(Exit, String), String> {
        let log = logs.join(format!("{name}.log"));
        let o = process::run(&build_spec(one_thread), &log)?;
        total.wall_s += o.usage.wall_s;
        total.user_s += o.usage.user_s;
        total.sys_s += o.usage.sys_s;
        total.max_rss_kb = total.max_rss_kb.max(o.usage.max_rss_kb);
        let text = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).to_string();
        Ok((o.exit, text))
    };
    let build_dir = dir.join(".lake").join("build");
    let aside = dir.join(".lake").join("build-first");
    let fail = |detail: String, total: Usage| Outcome {
        ok: false,
        detail,
        declined: None,
        usage: total,
    };
    let (exit0, log0) = build("0-initial", matches!(t.kind, EditsKind::Determinism))?;
    if let Some(reason) = crate::corpus::decline_marker(&log0) {
        return Ok(Outcome {
            ok: false,
            detail: String::new(),
            declined: Some(reason),
            usage: total,
        });
    }
    if exit0.limit() {
        return Ok(fail("the first build timed out".into(), total));
    }
    let (seed, steps) = match t.kind {
        EditsKind::Determinism => {
            fetch::remove_tree(&aside)?;
            if build_dir.exists() {
                std::fs::rename(&build_dir, &aside).map_err(|e| e.to_string())?;
            }
            let (exit1, log1) = build("1-default-threads", false)?;
            let (problems, _) = compare_builds(
                ctx,
                &dir,
                ("one-thread", "default-threads"),
                (exit0, &log0, &aside),
                (exit1, &log1, &build_dir),
            )?;
            return Ok(if problems.is_empty() {
                Outcome {
                    ok: true,
                    detail: "two clean builds (one thread, default threads) are identical".into(),
                    declined: None,
                    usage: total,
                }
            } else {
                fail(slean::truncate(&problems.join("\n"), 3000), total)
            });
        }
        EditsKind::Replay { seed, steps } => (seed, steps),
    };
    let mut rng = Rng::new(seed);
    let mut st = State::default();
    let mut done: Vec<String> = vec![];
    // The most files left over from earlier builds seen after any step.
    let mut stale_total = 0;
    for step in 1..=steps {
        let what = edit(&dir, t, &mut rng, &mut st)?;
        done.push(what);
        let (inc_exit, inc_log) = build(&format!("{step}-incremental"), false)?;
        fetch::remove_tree(&aside)?;
        if build_dir.exists() {
            std::fs::rename(&build_dir, &aside).map_err(|e| e.to_string())?;
        }
        let (clean_exit, clean_log) = build(&format!("{step}-clean"), false)?;
        let (problems, stale) = compare_builds(
            ctx,
            &dir,
            ("incremental", "clean"),
            (inc_exit, &inc_log, &aside),
            (clean_exit, &clean_log, &build_dir),
        )?;
        stale_total = stale_total.max(stale);
        // Continue from the incremental build's state.
        fetch::remove_tree(&build_dir)?;
        if aside.exists() {
            std::fs::rename(&aside, &build_dir).map_err(|e| e.to_string())?;
        }
        if !problems.is_empty() {
            return Ok(fail(
                format!(
                    "after step {step} of: {}\n{}",
                    done.iter()
                        .enumerate()
                        .map(|(i, d)| format!("{}. {d}", i + 1))
                        .collect::<Vec<_>>()
                        .join("; "),
                    slean::truncate(&problems.join("\n"), 3000)
                ),
                total,
            ));
        }
    }
    Ok(Outcome {
        ok: true,
        detail: format!(
            "{steps} steps: {}{}",
            done.join("; "),
            if stale_total > 0 {
                format!(" (up to {stale_total} files left over from earlier builds, not compared)")
            } else {
                String::new()
            }
        ),
        declined: None,
        usage: total,
    })
}

/// Runs the sequence with Lake (the positive control) and with `slean build`.
pub fn check(ctx: &Ctx, item: &Item, t: &EditsTask) -> Result<ItemResult, String> {
    let r = run_sequence(ctx, item, t, false)?;
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Edits,
        status: Status::NotRun,
        detail: String::new(),
        explained: None,
        decline_reason: None,
        reference_ok: Some(r.ok),
        reference_detail: if r.ok {
            String::new()
        } else {
            r.detail.clone()
        },
        reference_verdict: None,
        reference_usage: Some(r.usage),
        slean_usage: None,
    };
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let s = run_sequence(ctx, item, t, true)?;
    res.slean_usage = Some(s.usage);
    res.status = if let Some(reason) = s.declined {
        res.decline_reason = Some(reason);
        Status::Declined
    } else if s.ok {
        // The edits that ran, for the report.
        res.detail = s.detail;
        Status::Pass
    } else {
        res.detail = s.detail;
        Status::Fail
    };
    Ok(res)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_ignore_progress_and_order() {
        let a = "✔ [1/2] Built A (1.0s)\nwarning: ./A.lean:1:0: x\n⚠ [2/2] Replayed B\nwarning: ./B.lean:2:0: y\nBuild completed successfully (2 jobs).\n";
        let b = "warning: ./B.lean:2:0: y\n✔ [2/2] Built B (3.1s)\nwarning: ./A.lean:1:0: x\nBuild completed successfully (2 jobs).\n";
        assert_eq!(build_messages(a), build_messages(b));
        let c = "warning: ./A.lean:1:0: x\nwarning: ./B.lean:2:0: y\n42 modules: 38 up to date, 4 built, 0 failed (13.193 s, 0.082 s loading the workspace)\n";
        assert_eq!(build_messages(a), build_messages(c));
        assert!(!slean_build_summary(
            "x modules: 1 up to date, 2 built, 0 failed (1 s)"
        ));
    }

    #[test]
    fn sequences_are_reproducible() {
        let (mut a, mut b) = (Rng::new(7), Rng::new(7));
        for _ in 0..10 {
            assert_eq!(a.next(), b.next());
        }
        assert_ne!(Rng::new(7).next(), Rng::new(8).next());
    }
}
