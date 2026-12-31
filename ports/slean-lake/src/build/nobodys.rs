//! spec 031 FR138: an import of a module that nothing in the workspace builds, no library and no executable, and that isn't of
//! Lean's own library. `lean` takes whatever file it finds for it in the packages' library directories.

#![forbid(unsafe_code)]

use crate::build::native_slean::{Names, Of};
use crate::build::trace;
use crate::util::elog::{Failed, Log};
use lean_obj::{LString, Obj, Value};
use lean_types::containers::ListApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_base::names;
use slean_base::part::Part;
use slean_pack::held::{Found, Held, Observed, SearchPath};
use std::path::{Path, PathBuf};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn file_path(p: &Path) -> FilePath {
    FilePath::mk(LString::new(&p.to_string_lossy()))
}

/// What an import of a module that nobody builds brings with it.
#[derive(Default)]
pub(crate) struct Brings {
    /// The files that `lean` reads for it, and for what they import that nobody builds either, with the content id of one that is
    /// a pack. None where there are none: `lean` says so, or has the module itself.
    files: Vec<(PathBuf, Option<String>)>,
    /// The modules that those import and somebody builds.
    pub built: Vec<Name>,
}

impl Brings {
    /// The trace of the files, if there are any.
    pub fn trace(&self, log: &mut Log) -> Result<Option<Obj>, Failed> {
        let mut all: Option<Obj> = None;
        let mut takes = |file: &Path, hash: u64| {
            let its = trace::of_hash(hash, LString::new(&file.to_string_lossy()));
            let nil = || trace::build_trace_nil(LString::new("imports that nothing builds"));
            all = Some(trace::build_trace_mix(all.take().unwrap_or_else(nil), its));
        };
        for (file, id) in &self.files {
            // (a pack's content id is its content's, spec 017 FR74)
            if let Some(id) = id {
                takes(file, trace::of_string(&LString::new(id)));
            }
            for part in Part::LEVELS.map(|part| part.beside(file)) {
                if slean_base::observe::is_file(&part) {
                    let hash = trace::compute_bin_file_hash(&file_path(&part));
                    takes(&part, log.io(hash)?);
                }
            }
        }
        Ok(all)
    }
}

/// What the import `module` of the file `importer` brings with it. Asked once whatever the importer's package makes before its modules
/// is there.
///
/// An error where the file is of an earlier build of the workspace: nothing keeps it up to date, and a build from nothing
/// wouldn't have it. And where it imports the root of an executable that several packages have: it doesn't say which. `names`: of the build that asks.
pub(crate) fn brought_by(
    module: &Name,
    importer: &str,
    (ws, names): (&Obj, &Names),
    log: &mut Log,
) -> Result<Brings, Failed> {
    use crate::config::config_target as targets;
    use targets::{is_known_as_leans, note_as_leans};
    let first = lean_types::names::kept(module);
    let mut brings = Brings::default();
    if is_known_as_leans(&root(&first), ws) {
        return Ok(brings);
    }
    let dir = |d: &FilePath| PathBuf::from(d.to_string().as_str());
    let packages = crate::config::workspace::lean_path(ws);
    let leans = FilePath::cast_ref(field(field(field(ws, 0), 1), 3)).to_string();
    let leans = PathBuf::from(leans.as_str());
    let dirs = packages.iter().map(dir).chain([leans.clone()]).collect();
    let path: SearchPath<'_, _, PathBuf> = SearchPath::new(&Observed, dirs);
    let mut seen = std::collections::BTreeSet::from([first.clone()]);
    let mut left = vec![first];
    while let Some(m) = left.pop() {
        if is_known_as_leans(&root(&m), ws) {
            continue;
        }
        let found = path.module(&m).map_err(|e| log.error(&e.to_string()))?;
        let Some(found) = found else {
            continue;
        };
        // (a package's pack is an install's; one of another slean's is made again by a build, which there is none of)
        let (file, is_of_a_build) = match &found {
            Found::Files(file) => (file.as_path(), false),
            Found::Held(held) => (held.path(), matches!(held, Held::Package(..))),
            Found::Other(file) => (file.as_path(), true),
        };
        if file.starts_with(&leans) {
            // (the first directory that has something of that name: no package's does)
            note_as_leans(root(&m), ws);
            continue;
        }
        if is_of_a_build || is_built_by_lake(file) {
            return Err(log.error(&format!(
                "{importer}: imports `{m}`, which no library or executable of the workspace has. The one that `{}` holds is from \
                 an earlier build. Add `{m}` to a `lean_lib`, or take the import out",
                file.display()
            )));
        }
        let there = slean_ir::fileenv::OnDisk::beside(&m.clone().into(), file);
        let there = there.map_err(|e| log.error(&e))?;
        // (spec 017 FR88: that's the one that the importer's trace names)
        let id = there.pack().map(|p| p.content_id());
        if let Some(id) = id {
            names.name(file, Some(id), Of::Package);
        }
        let id = id.map(|id| slean_base::hash::hex(&id));
        brings.files.push((file.to_owned(), id));
        let (_, imports) = there.imports().map_err(|e| log.error(&e))?;
        for (imported, _) in imports {
            let imported: names::Name = (*imported).clone();
            if !seen.insert(imported.clone()) {
                continue;
            }
            let module = lean_types::names::object(&imported);
            let found = targets::workspace_find_imported(module.clone(), None, ws);
            match found.as_slice() {
                [] => left.push(imported),
                [first, _, ..] if targets::is_a_root(first) => {
                    return Err(log.error(&format!(
                        "{importer}: could not disambiguate the module `{imported}`, which `{m}` imports; multiple packages have an \
                         executable of that root, and no library or executable of the workspace has `{m}`"
                    )));
                }
                _ => brings.built.push(module),
            }
        }
    }
    Ok(brings)
}

/// Whether the import `module`, which nobody builds, is of Lean's own library, and so brings nothing with it.
pub(crate) fn is_leans(module: &Name, (ws, names): (&Obj, &Names)) -> bool {
    use crate::config::config_target::is_known_as_leans;
    let first = root(&lean_types::names::kept(module));
    is_known_as_leans(&first, ws) || {
        // (what it says of any other is said once its importer's jobs ask)
        let mut log = Log::of(lean_obj::LArray::<Obj>::new().into_obj());
        let _ = brought_by(module, "", (ws, names), &mut log);
        is_known_as_leans(&first, ws)
    }
}

/// The same, where that's known by now: nothing is looked for.
pub(crate) fn is_known(module: &Name, ws: &Obj) -> bool {
    let first = root(&lean_types::names::kept(module));
    crate::config::config_target::is_known_as_leans(&first, ws)
}

/// What a walk over the imports below a module knows of those that nobody builds.
#[derive(Default)]
pub(crate) struct Below {
    /// The first parts of names that are Lean's own library's (most of such imports are, and it's asked for each module anew).
    leans: std::collections::BTreeSet<names::Name>,
}

/// The first part of the name `m`.
fn root(m: &names::Name) -> names::Name {
    m.parts().next().into_iter().collect()
}

impl Below {
    /// The modules that come with the import `module`, which nobody builds, of the file `importer`: those that the file which `lean`
    /// finds for it imports and somebody builds. Whoever is above `importer` has to give `lean` their files, as those of any other
    /// module below it: in the search path `lean` could find another package's module of the same name.
    pub fn modules(
        &mut self,
        module: &Name,
        importer: impl FnOnce() -> String,
        (ws, names): (&Obj, &Names),
        log: &mut Obj,
    ) -> Result<Vec<Obj>, Obj> {
        use crate::config::config_target::{is_known_as_leans, workspace_find_imported};
        let first = root(&lean_types::names::kept(module));
        if self.leans.contains(&first) {
            return Ok(Vec::new());
        }
        let mut l = Log::of(std::mem::replace(log, Obj::boxed(0)));
        let brings = match brought_by(module, &importer(), (ws, names), &mut l) {
            Ok(brings) => brings,
            Err(e) => return Err(l.finish(Err(e))),
        };
        *log = l.take();
        if is_known_as_leans(&first, ws) {
            self.leans.insert(first);
        }
        let of_name = |m| workspace_find_imported(m, None, ws).get(0).cloned();
        Ok(brings.built.into_iter().filter_map(of_name).collect())
    }
}

/// Whether Lake built the module that `file` is a file of: its trace is there, or its pack has it. One that can't be read is one, too.
fn is_built_by_lake(file: &Path) -> bool {
    let trace = crate::build::common::record_text(&Part::Trace.beside(file));
    !trace.is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
