//! spec 043 FR25: a snapshot of `--incr-save` (Lean v4.36.0's `IncrSnapshot`, `src/Lean/Elab/Frontend.lean`), which is
//! five files: `F`, the region; `F.deps`, the modules it was saved over (Lean's file); `F.packs`, the packs whose rows
//! it refers to (spec 017 FR54); `F.libraries`, the precompiled libraries that its run loaded, whose functions its
//! closures can be over (spec 015 FR77); and `F.seal`. The region is read without a walk, on the seal's word (spec 017
//! FR22), so the seal says all that its pointers lead to: what each of the other files holds, and what the module files
//! held that it was saved over. [`Snapshot`] is the one way to any of them. The region also holds which names several of
//! the modules have ([`with_names_taken`]), as an import notes them.

use super::{
    header_env, read_module_artifact_regions, region_imports, regions_to_module_artifacts,
};
use crate::reuse::batch::{beside_root, split_root};
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi as _};
use lean_types::lean::elab::frontend::IncrSnapshot;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use slean_olean::seal;
use slean_olean_abi::import::Taken;
use slean_olean_abi::reader;

pub(super) struct Snapshot {
    path: FilePath,
    /// What the seal says, a line each: what the region holds, what each of [`BESIDE`] does, and what stands for each
    /// module file ([`file_line`]).
    said: Vec<String>,
}

/// The files beside a snapshot, by their endings.
const BESIDE: [&str; 3] = ["deps", "packs", "libraries"];

/// Why a snapshot is none, for the run to start from nothing (spec 043 FR8).
fn no_snapshot(why: impl std::fmt::Display) -> IoError {
    IoError::user_error(LString::new(&why.to_string()))
}

/// The tag of what [`with_names_taken`] puts beside a region's root.
const NAMES_TAKEN: &str = "slean-names-taken-1";

/// A name of the module at the first place that the environment finds in the module at the second ([`Taken`]).
type TakenName = Prod<Nat, Prod<Nat, Name>>;

/// spec 015 FR73, FR78: the root `root` of a region with the names beside it that several modules have which `env` imports,
/// where there are any. An import notes them, and the environment itself doesn't say.
fn with_names_taken(root: &Obj, env: &LeanEnvironment) -> Obj {
    let taken = crate::env::environment::names_taken(env);
    if taken.is_empty() {
        return root.clone();
    }
    let name = |t: &Taken| crate::env::module_data::name_with(&t.name);
    let place = |i: u32| Nat::small(i as usize);
    let of = |t: &Taken| TakenName::new(place(t.module), Prod::new(place(t.by), name(t)));
    let taken: Vec<TakenName> = taken.iter().map(of).collect();
    beside_root(
        root.clone(),
        NAMES_TAKEN,
        LArray::from_vec(taken).into_obj(),
    )
}

/// The root and the names that [`with_names_taken`] made one of.
fn split_names_taken(root: Obj) -> (Obj, Vec<Taken>) {
    let Some((root, taken)) = split_root(&root, NAMES_TAKEN) else {
        return (root, Vec::new());
    };
    let place = |i: &Nat| i.to_u64().and_then(|i| u32::try_from(i).ok());
    let of = |t: &TakenName| {
        let (module, by) = (place(t.fst())?, place(t.snd().fst())?);
        let name = crate::env::module_data::name_components(t.snd().snd());
        Some(Taken { module, by, name })
    };
    let taken = LArray::<TakenName>::from_obj(taken);
    (root, taken.iter().filter_map(of).collect())
}

fn beside(path: &FilePath, what: &str) -> FilePath {
    slean_init::system::init::system::file_path::add_extension(path.clone(), &LString::new(what))
}

fn beside_line(what: &str, text: &LString) -> String {
    let of = slean_base::hash::digest(text.as_str().as_bytes());
    format!("{what} {}", seal::holds(&of))
}

/// What the seal says of the module file `path`, for whose bytes `known` stands (spec 011 FR32).
fn file_line(path: &str, known: reader::Known) -> String {
    match known {
        reader::Known::File(id) => format!("file {id} {path}"),
        reader::Known::Bytes(of) => format!("bytes {} {path}", seal::holds(&of)),
    }
}

/// The module files that `regions` were read of, each with its region's root: those built from a pack's rows left out,
/// which `F.packs` says.
fn files_of(regions: &LArray<CompactedRegion>) -> Vec<(String, usize)> {
    let read = crate::elab::import::read_from(regions).into_iter();
    read.filter(|(.., pack)| pack.is_none())
        .map(|(path, root, _)| (path, root))
        .collect()
}

impl Snapshot {
    /// Saves `root`, the state that a run over `env` leaves, at `path`. Its seal is written last: until then, and where
    /// nothing stands for one of the module files any more, a load finds no snapshot.
    pub(super) fn save(path: &FilePath, env: &LeanEnvironment, root: &Obj) -> Result<(), IoError> {
        let header = crate::env::environment::header(env);
        let (regions, packs) = (header.regions(), packs_of(env));
        let saved = {
            // (the objects built from the packs are referred to by their rows)
            let _packs = crate::env::pack_read::snapshot_packs(&packs);
            let key = Name::str(Name::anonymous(), LString::new("_snap"));
            region_imports::snapshot_region_save(path, &key, &with_names_taken(root, env), regions)?
        };
        let deps = crate::data::data::json_from_to::array_to_json(
            ::lean_obj::retype(
                crate::lean_globals::lean::setup::INST_TO_JSON_MODULE_ARTIFACTS
                    .get()
                    .clone(),
            ),
            ::lean_obj::retype(regions_to_module_artifacts(regions)),
        );
        let libraries = crate::compiler_ir::compiler::init_attr::load_lists().join("\n");
        let texts = [
            crate::data::data::json::compress(deps),
            LString::new(&packs_text(&packs)),
            LString::new(&libraries),
        ];
        for (what, text) in BESIDE.iter().zip(&texts) {
            slean_init::system::init::system::io::write_file(&beside(path, what), text)?;
        }
        if let Err(why) = seal_all(path, saved.snd().as_str(), &texts, regions) {
            slean_base::logln!("incr", "slean incr: the snapshot is not sealed: {why}");
        }
        lean_types::externs::init::system::io::forget(saved.fst().clone());
        Ok(())
    }

    /// The snapshot at `path`: an error unless this user's slean saved it, whole.
    pub(super) fn open(path: &FilePath) -> Result<Snapshot, IoError> {
        let said = seal::key().and_then(|key| seal::said(&key, path.to_string().as_str().as_ref()));
        let said = said.map_err(no_snapshot)?;
        match said.len() > BESIDE.len() {
            true => Ok(Snapshot {
                path: path.clone(),
                said,
            }),
            false => Err(no_snapshot("a snapshot that wasn't saved whole")),
        }
    }

    /// The text of the file beside it that ends in `what`: an error when it's another than the one sealed.
    fn beside(&self, what: &str) -> Result<LString, IoError> {
        let file = beside(&self.path, what);
        let text = slean_init::system::init::system::io::read_file(&file)?;
        match self.said.contains(&beside_line(what, &text)) {
            true => Ok(text),
            false => Err(no_snapshot(format!("its {what} file is another"))),
        }
    }

    /// spec 015 FR77: an error unless its run had loaded the precompiled libraries `lists`: each file is named after its
    /// contents, the builds of the modules among them.
    pub(super) fn check_libraries(&self, lists: &[String]) -> Result<(), IoError> {
        let saved = self.beside("libraries")?;
        match saved.as_str().lines().eq(lists.iter().map(String::as_str)) {
            true => Ok(()),
            false => Err(no_snapshot(
                "the precompiled libraries of its imports are not those it was saved with",
            )),
        }
    }

    /// What was saved, mapped back in after the modules it was saved over.
    pub(super) fn read(&self) -> Result<IncrSnapshot, IoError> {
        let regions = read_modules(self.beside("deps")?)?;
        self.check_modules(&regions)?;
        let packs = read_packs(self.beside("packs")?.as_str())?;
        let _packs = crate::env::pack_read::snapshot_packs(&packs);
        let r = region_imports::compacted_region_read(&self.path, &regions)?;
        // (the reader asked the seal that's there by now, of whoever saved there last)
        let (file, root) = (self.path.to_string(), r.fst().addr());
        let region = reader::bytes_of(file.as_str(), root);
        let at = reader::span_of(file.as_str(), root);
        let (Some(at), true) = (
            at,
            region.map(|of| seal::holds(&of)).as_ref() == self.said.first(),
        ) else {
            return Err(no_snapshot("it was saved again as it was read"));
        };
        slean_kernel_lean::environment::note_snapshot(at);
        let (root, taken) = split_names_taken(r.fst().clone());
        // spec 043 FR4: a slean snapshot's root also holds its commands' recordings.
        let incr: IncrSnapshot = Value::from_obj(crate::reuse::batch::unwrap_root(root));
        // Its environment's modules were read from those packs: a snapshot saved after it names them.
        if let Some(env) = header_env(incr.snap()) {
            crate::env::environment::note_names_taken(&env, taken);
            let header = crate::env::environment::header(&env);
            crate::env::pack_read::note_packs_read(header.regions(), &packs);
        }
        Ok(incr)
    }

    /// An error unless the module files that `regions` were just read of hold what they held when it was saved: its
    /// pointers lead into them.
    fn check_modules(&self, regions: &LArray<CompactedRegion>) -> Result<(), IoError> {
        let said = self.said[1 + BESIDE.len()..].iter().map(String::as_str);
        let said: slean_base::hash::table::FxHashSet<&str> = said.collect();
        let files = files_of(regions);
        let same = slean_base::concurrency::par_map(files.len(), |i| {
            let (path, root) = &files[i];
            let is = |known| said.contains(file_line(path, known).as_str());
            let id = reader::identity_of(path, *root).flatten();
            id.is_some_and(|(id, _)| is(reader::Known::File(id)))
                || reader::bytes_of(path, *root).is_some_and(|of| is(reader::Known::Bytes(of)))
        });
        if said.len() == files.len() && same.iter().all(|same| *same) {
            return Ok(());
        }
        let other = same.iter().position(|same| !same).map(|i| &*files[i].0);
        Err(no_snapshot(format!(
            "{} changed since the snapshot was saved",
            other.unwrap_or("the list of its module files")
        )))
    }
}

/// Seals the snapshot at `path`, whose region, of which the seal is to say `region`, and files beside it, `texts`, are
/// written, over the module files that `regions` were read of. (Another run may have saved there meanwhile: then the seal
/// speaks of other files than those there, and there's no snapshot.)
fn seal_all(
    path: &FilePath,
    region: &str,
    texts: &[LString; 3],
    regions: &LArray<CompactedRegion>,
) -> Result<(), String> {
    let file = path.to_string();
    let key = seal::key()?;
    let files = files_of(regions);
    let known = reader::stand_for(&files).ok_or("nothing stands for one of its module files")?;
    let beside = BESIDE.iter().zip(texts).map(|(w, t)| beside_line(w, t));
    let files = files.iter().zip(known).map(|((p, _), k)| file_line(p, k));
    let region = [region.to_owned()].into_iter();
    let said: Vec<String> = region.chain(beside).chain(files).collect();
    seal::seal(&key, file.as_str().as_ref(), &said)
}

/// The modules that a snapshot's `.deps` file, its `text`, names, read by striped worker tasks as Lean's
/// `loadIncrSnapshot` does.
fn read_modules(text: LString) -> Result<LArray<CompactedRegion>, IoError> {
    let parsed = match crate::data::data::json_parse::parse(text).view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => {
            crate::data::data::json_from_to::array_from_json_q_as(
                crate::lean_globals::lean::setup::INST_FROM_JSON_MODULE_ARTIFACTS
                    .get()
                    .clone(),
                a0.clone(),
            )
        }
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            lean_types::init::prelude::Except::error(a0.clone())
        }
        lean_types::init::prelude::ExceptView::_Phantom(n, _) => match n {},
    };
    let module_arts: LArray<lean_types::lean::setup::ModuleArtifacts> = match parsed.view() {
        lean_types::init::prelude::ExceptView::Ok { a0 } => a0.clone(),
        lean_types::init::prelude::ExceptView::Error { a0 } => {
            return Err(no_snapshot(format!("its deps file: {}", a0.as_str())));
        }
        lean_types::init::prelude::ExceptView::_Phantom(n, _) => match n {},
    };
    let default_num_workers = std::cmp::min(
        lean_types::externs::init::system::platform::get_hardware_concurrency(Obj::boxed(0))
            as usize,
        4,
    );
    let env_workers =
        lean_types::externs::init::system::io::get_env(&LString::new("LEAN_IMPORT_WORKERS"))
            .get()
            .and_then(|s| {
                slean_init::core_data::init::data::string::slice::str_to_nat_q(s.as_str())
            })
            .and_then(|n| n.to_u64());
    let num_workers = std::cmp::max(1, env_workers.map_or(default_num_workers, |n| n as usize));
    let mut chunk_tasks = Vec::with_capacity(num_workers);
    for w in 0..num_workers {
        let act = lean_obj::closure::Closure::from_fn_with(
            vec![
                module_arts.clone().into_obj(),
                Obj::boxed(w),
                Obj::boxed(num_workers),
            ],
            1,
            |caps, _| {
                let arts = LArray::<lean_types::lean::setup::ModuleArtifacts>::cast_ref(&caps[0]);
                let (w, n) = (caps[1].unbox().unwrap_or(0), caps[2].unbox().unwrap_or(1));
                let r: Result<LArray<CompactedRegion>, IoError> = (|| {
                    let mut regions: Vec<CompactedRegion> = Vec::new();
                    let mut i = w;
                    while i < arts.len() {
                        regions.extend(
                            read_module_artifact_regions(
                                arts.iter().nth(i).cloned().expect("in bounds"),
                            )?
                            .iter()
                            .cloned(),
                        );
                        i += n;
                    }
                    Ok(LArray::from_vec(regions))
                })();
                lean_obj::closure::est_out(r.map(|a| a.into_obj()).map_err(|e| e.into_obj()))
            },
        );
        chunk_tasks.push(::lean_obj::retype::<
            _,
            lean_types::Task<lean_types::init::prelude::Except<IoError, LArray<CompactedRegion>>>,
        >(slean_init::system::init::system::io::io_as_task(
            act.into_obj(),
            Nat::small(0),
        )));
    }
    let mut dep_regions = Vec::with_capacity(module_arts.len() * 4);
    for t in chunk_tasks {
        match t.get().view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => {
                dep_regions.extend(a0.iter().cloned())
            }
            lean_types::init::prelude::ExceptView::Error { a0 } => return Err(a0.clone()),
            lean_types::init::prelude::ExceptView::_Phantom(n, _) => match n {},
        }
    }
    Ok(LArray::from_vec(dep_regions))
}

/// spec 017 FR54: the packs a snapshot of `env` may refer to the rows of: those its modules were read
/// from, each once, in order, by its path and which the import read (one replaced since
/// is another: a load of the snapshot is refused, [`read_packs`]).
fn packs_of(env: &LeanEnvironment) -> Vec<(std::path::PathBuf, slean_pack::raw::Key)> {
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let regions = crate::env::environment::header(env).regions().clone();
    let read = crate::elab::import::module_files(env);
    let pack = |(r, read): (&CompactedRegion, _)| match read {
        Some(crate::elab::import::ReadFrom::Pack(id)) => {
            let path = r.file_path().to_string();
            Some((std::path::PathBuf::from(path.as_str()), id))
        }
        _ => None,
    };
    let packs = regions.iter().zip(read).filter_map(pack);
    packs.filter(|p| seen.insert(p.clone())).collect()
}

/// spec 017 FR54: the packs a snapshot refers to the rows of, a line each: the
/// pack's content id in hexadecimal, a space, its path.
fn packs_text(packs: &[(std::path::PathBuf, slean_pack::raw::Key)]) -> String {
    let mut text = String::new();
    for (p, id) in packs {
        for b in id.content_id() {
            text.push_str(&format!("{b:02x}"));
        }
        text.push(' ');
        text.push_str(&p.to_string_lossy());
        text.push('\n');
    }
    text
}

/// spec 017 FR54: the packs that a snapshot refers to the rows of ([`packs_text`]'s `text`), in its order, each
/// checked to be the pack it was saved over (its content id): a pack changed since is no snapshot.
fn read_packs(text: &str) -> Result<Vec<(std::path::PathBuf, slean_pack::raw::Key)>, IoError> {
    let mut out = Vec::new();
    for line in text.lines() {
        let Some((hex, p)) = line.split_once(' ') else {
            return Err(no_snapshot(format!("not a pack line: {line}")));
        };
        let p = std::path::PathBuf::from(p);
        let now = crate::env::pack_read::pack_id(&p);
        let is = |key: &slean_pack::raw::Key| {
            let id = key.content_id();
            id.iter().map(|b| format!("{b:02x}")).collect::<String>() == hex
        };
        let Some(id) = now.filter(is) else {
            return Err(no_snapshot(format!(
                "the pack {} changed since the snapshot was saved",
                p.display()
            )));
        };
        out.push((p, id));
    }
    Ok(out)
}
