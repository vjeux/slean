//! spec 031 FR129: the journal of a project: what each build of one of its modules changed.
//!
//! A line of `slean-changes.jsonl` in the project's build directory says it of one module, once its new files
//! are in place: which file it is, the hash of its content before and after, and what differs
//! ([`slean_pack::changes`]), or that anything may. Files that no line explains, those another program wrote or
//! a build that ended before its line, may differ in anything too.
//!
//! A name that one module gets and another has is no difference of the one: a module that imports both can fail
//! now, or find the other's, without asking for the name. The line of one of the two says that anything may
//! differ: the module that got the name finds the other's files, or, while those are being built, the other
//! finds the line.

#![forbid(unsafe_code)]

use crate::build::native_slean;
use crate::config::{package, workspace};
use lean_obj::Obj;
use lean_types::ListApi as _;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_base::sync::{Mutex, lock_file};
use slean_pack::adapter::open_mapped;
use slean_pack::changes::{self, Changed, Changes, Names};
use slean_pack::raw::Pack;
use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

/// The journal of the workspace `ws`.
fn journal(ws: &Obj) -> PathBuf {
    path(package::build_dir(workspace::root(ws))).join("slean-changes.jsonl")
}

fn path(f: FilePath) -> PathBuf {
    PathBuf::from(f.to_string().as_str())
}

/// A module before a build of it: its pack, when it has one of its own, and where the journal ended.
pub(crate) struct Before {
    pack: Option<Pack>,
    end: u64,
}

/// The module `m` of the workspace `ws` as it is now, its files still there. (Its pack is read, not mapped: the
/// build removes the file.)
pub(crate) fn before(ws: &Obj, m: &Obj) -> Before {
    let end = File::open(journal(ws)).and_then(|mut f| whole_lines(&mut f));
    let bytes = native_slean::own_file(m).and_then(|f| std::fs::read(f).ok());
    Before {
        end: end.unwrap_or(0),
        pack: bytes.and_then(|b| Pack::open(std::sync::Arc::new(b)).ok()),
    }
}

/// Writes in the journal of the workspace `ws` what the build of its module `m`, which was `before`, changed.
/// A line that cannot be written is left out: no line explains the files then.
pub(crate) fn note(ws: &Obj, m: &Obj, before: &Before) {
    let start = std::time::Instant::now();
    if let Some(file) = native_slean::own_file(m) {
        match write(ws, &file, before) {
            Ok(None) => {}
            Ok(Some(line)) => {
                slean_base::logln!("lake-journal", "{:?} {}", start.elapsed(), line.trim_end())
            }
            Err(e) => slean_base::logln!("lake-journal", "{}: {e}", file.display()),
        }
    }
}

/// Writes the module file `file`'s line in the journal of `ws`: that line, if it needs one.
fn write(ws: &Obj, file: &Path, before: &Before) -> Result<Option<String>, String> {
    let at = journal(ws);
    let io = |e: std::io::Error| format!("{}: {e}", at.display());
    let new = open_mapped(file).ok_or("its pack cannot be read")?;
    let mut changed = match &before.pack {
        Some(old) => changes::compare(old, &new).map_err(|e| e.to_string())?,
        None => Changed::All("it had no files".to_string()),
    };
    if let Some(dir) = at.parent() {
        std::fs::create_dir_all(dir).map_err(io)?;
    }
    let mut open = std::fs::OpenOptions::new();
    let mut f = open
        .read(true)
        .append(true)
        .create(true)
        .open(&at)
        .map_err(io)?;
    lock_file(&f, false).map_err(io)?;
    let end = whole_lines(&mut f).map_err(io)?;
    // (a line that a process ended in the middle of)
    f.set_len(end).map_err(io)?;
    let mut known = KNOWN.lock().unwrap_or_else(|e| e.into_inner());
    if known.as_ref().is_some_and(|k| k.end != end) {
        // (another process wrote the last line)
        *known = None;
    }
    if let Changed::Names(c) = &changed {
        let mut twice = got_since(&mut f, before.end, end, file).map_err(io)?;
        if twice.is_none() && !c.declared.is_empty() {
            let known = known.get_or_insert_with(|| Known::read(ws, end));
            twice = known.elsewhere(file, &c.declared);
        }
        if let Some(name) = twice {
            changed = Changed::All(format!("another module has {name}"));
        }
    }
    if changed == Changed::Names(Changes::default()) {
        return Ok(None);
    }
    let root = path(workspace::dir(ws));
    let name = file.strip_prefix(&root).unwrap_or(file);
    let line = line(name, before.pack.as_ref(), &new, &changed);
    if let Some(known) = &mut *known {
        known.declares(file, names_of(file));
        known.end = end + line.len() as u64;
    }
    f.write_all(line.as_bytes()).map_err(io)?;
    Ok(Some(line))
}

/// Where the last whole line of the journal `f` ends.
fn whole_lines(f: &mut File) -> std::io::Result<u64> {
    let (mut end, mut buf) = (f.seek(SeekFrom::End(0))?, vec![0; 4096]);
    while end > 0 {
        let at = end.saturating_sub(buf.len() as u64);
        let read = &mut buf[..(end - at) as usize];
        f.seek(SeekFrom::Start(at))?;
        f.read_exact(read)?;
        if let Some(i) = read.iter().rposition(|&b| b == b'\n') {
            return Ok(at + i as u64 + 1);
        }
        end = at;
    }
    Ok(0)
}

/// A name that the module file `file` declares and another module got between `from` and `end` in the journal
/// `f`, while `file` was away.
fn got_since(f: &mut File, from: u64, end: u64, file: &Path) -> std::io::Result<Option<String>> {
    if from == end {
        return Ok(None);
    }
    if from > end {
        return Ok(Some("a name, in a journal that is gone,".to_string()));
    }
    let mut lines = vec![0; (end - from) as usize];
    f.seek(SeekFrom::Start(from))?;
    f.read_exact(&mut lines)?;
    let mut own: Option<FxHashSet<u64>> = None;
    for line in lines.split_inclusive(|&b| b == b'\n') {
        let line: serde_json::Value = serde_json::from_slice(line)?;
        for name in line["declared"].as_array().into_iter().flatten() {
            let hash = name[0]
                .as_str()
                .and_then(|h| u64::from_str_radix(h, 16).ok());
            let own = own.get_or_insert_with(|| names_of(file).into_iter().collect());
            if hash.is_none_or(|h| own.contains(&h)) {
                return Ok(Some(name[1].as_str().unwrap_or_default().to_string()));
            }
        }
    }
    Ok(None)
}

/// The line that says that the module file `file` was `old`, is `new`, and what `changed`.
fn line(file: &Path, old: Option<&Pack>, new: &Pack, changed: &Changed) -> String {
    let id = |p: &Pack| -> String { p.content_id.iter().map(|b| format!("{b:02x}")).collect() };
    let mut line = serde_json::json!({
        "file": file.to_string_lossy(),
        "old": old.map(id),
        "new": id(new),
    });
    match changed {
        Changed::All(why) => line["all"] = why.as_str().into(),
        Changed::Names(c) => {
            let names = |names: &Names| -> serde_json::Value {
                let name = |(h, name)| serde_json::json!([format!("{h:016x}"), name]);
                names.iter().map(name).collect()
            };
            line["declared"] = names(&c.declared);
            line["entries"] = names(&c.entries);
            line["ranges"] = names(&c.ranges);
            line["own"] = c.own.iter().map(String::as_str).collect();
        }
    }
    format!("{line}\n")
}

/// The names that the module file `file` declares.
fn names_of(file: &Path) -> Vec<u64> {
    let modules = changes::declared(file).unwrap_or_default();
    modules.into_iter().flat_map(|(_, names)| names).collect()
}

/// The names that the modules on a project's search path declare.
struct Known {
    /// The number of each module, by the `.slean` it has or would have for its own.
    files: FxHashMap<PathBuf, u32>,
    /// For each name, by its hash, the module that declares it, or [`SEVERAL`].
    by: FxHashMap<u64, u32>,
    /// Where the journal ended when this was last right.
    end: u64,
}

const SEVERAL: u32 = u32::MAX;

/// What this build knows, once one of its modules got a name.
static KNOWN: Mutex<Option<Known>> = Mutex::new(None);

/// A build starts: the files may be others than those an earlier one of this process read.
pub(crate) fn begin() {
    *KNOWN.lock().unwrap_or_else(|e| e.into_inner()) = None;
}

impl Known {
    /// What the files on the search path of the workspace `ws` declare, its journal ending at `end`.
    fn read(ws: &Obj, end: u64) -> Known {
        let mut files = Vec::new();
        let dirs = workspace::lean_path(ws)
            .iter()
            .map(|d| path(d.clone()))
            .collect::<Vec<_>>();
        for dir in dirs.into_iter().chain(native_slean::toolchain_lib_dir()) {
            module_files(&dir, &dir, &mut files);
        }
        let read = |i: usize| changes::declared(&files[i].1);
        let modules = slean_base::concurrency::par_map(files.len(), read);
        let mut known = Known {
            files: FxHashMap::default(),
            by: FxHashMap::default(),
            end,
        };
        for ((dir, file), modules) in files.iter().zip(modules) {
            // (one that cannot be read cannot be imported)
            for (module, names) in modules.unwrap_or_default() {
                let own = match module {
                    Some(module) => slean_base::modname::path(dir, &module, "slean"),
                    None => file.with_extension("slean"),
                };
                known.declares(&own, names);
            }
        }
        known
    }

    /// The module of the file `file` declares `names`.
    fn declares(&mut self, file: &Path, names: Vec<u64>) {
        let next = self.files.len() as u32;
        let id = *self.files.entry(file.to_path_buf()).or_insert(next);
        for n in names {
            let by = self.by.entry(n).or_insert(id);
            if *by != id {
                *by = SEVERAL;
            }
        }
    }

    /// One of `names` that another file than `file` declares, or did.
    fn elsewhere(&self, file: &Path, names: &Names) -> Option<String> {
        let own = self.files.get(file);
        let other = |(h, _): &(&u64, _)| self.by.get(h).is_some_and(|id| Some(id) != own);
        names.iter().find(other).map(|(_, name)| name.clone())
    }
}

/// The module files of the directory `root` that are in `dir`, or below it: `X.slean`, a module's or a
/// package's, and `X.olean`, which Lean wrote.
fn module_files(root: &Path, dir: &Path, files: &mut Vec<(PathBuf, PathBuf)>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let f = e.path();
        if e.file_type().is_ok_and(|t| t.is_dir()) {
            module_files(root, &f, files);
        } else if f.extension().is_some_and(|x| x == "slean" || x == "olean") {
            files.push((root.to_path_buf(), f));
        }
    }
}
