//! spec 017 FR45: Lake's own module build in native mode (the default: not `SLEAN_PACK=0`), on
//! [`crate::slean_files`]: a module is built as its
//! own `.slean` and found where `lean` finds it (its library directory's store or its own
//! `.slean`, or a store of another of the workspace's library directories, as a CDN install
//! places it); its artifacts are that file, hashed as its parts (the `.olean` files' bytes), so
//! that the traces are Lake's and importers' `--setup` names the file in Lake's shape.

use crate::build::module_hash::{ModuleHash, PartHash};
use crate::config::module as md;
use crate::slean_files::{self, Held};
use lean_obj::{LString, Obj};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_base::names::Name;
use slean_base::part::Part;
use slean_base::sync::OnceLock;
use slean_base::toolchain::Toolchain;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// Whether this process builds natively.
pub fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    // With this slean's `lean` only: stock Lean's cannot write `.slean` files.
    *E.get_or_init(|| toolchain().is_some_and(|t| slean_files::from_env_for(&t)))
}

fn path(f: &FilePath) -> PathBuf {
    PathBuf::from(f.to_string().as_str())
}

/// The toolchain whose `lean` builds the modules (asked once: spec 031 FR85 step 2.1, `held` asks for
/// every module three times a build).
fn toolchain() -> Option<Toolchain> {
    static IT: OnceLock<Option<Toolchain>> = OnceLock::new();
    IT.get_or_init(|| crate::config::install_path::lean_root(None))
        .clone()
}

/// Whether the modules this process builds are this slean's (spec 017 FR73): the `lean` it builds with is
/// its own ([`Toolchain::is_own`]), whether that writes packs or, under `SLEAN_PACK=0`, `.olean` files.
pub fn own_lean() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| toolchain().is_some_and(|t| t.is_own()))
}

/// The module whose `.olean` is `olean`, under its library directory `lib`.
fn module_at(lib: &Path, olean: &Path) -> Option<Name> {
    slean_base::modname::of_path(&olean.strip_prefix(lib).ok()?.with_extension(""))
}

/// The pack that module `m` is in, in native mode (`slean_pack::held`), and its name: as `lean` reads it from its package's
/// library directory, and never from another one's, whose modules may have the same names.
pub fn held(m: &Obj) -> Option<(Held, Name)> {
    if !enabled() {
        return None;
    }
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let olean = path(&md::olean_file(m.clone()));
    let name = module_at(&lib, &olean)?;
    Some((slean_pack::held::find(&lib, &name)?, name))
}

/// spec 017 DEC-12: module `m`, whose outputs were removed, out of the package pack holding it, if one
/// does (`slean_pack::held::hide`).
pub fn hide(m: &Obj) -> std::io::Result<()> {
    built_into(m);
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    match module_at(&lib, &path(&md::olean_file(m.clone()))) {
        Some(name) => slean_files::hide(&lib, &name),
        None => Ok(()),
    }
}

/// This process builds module `m`, or puts it there from Lake's artifact cache ([`ended_well`]).
pub fn built_into(m: &Obj) {
    let lib = path(&crate::config::package::lean_lib_dir(md::module_pkg(m)));
    let mut into = BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner());
    into.insert(lib);
}

/// The packages' directories of modules that this process builds modules into ([`ended_well`]).
static BUILT_INTO: slean_base::sync::Mutex<std::collections::BTreeSet<PathBuf>> =
    slean_base::sync::Mutex::new(std::collections::BTreeSet::new());

/// spec 017 FR73: the build ended well, so what another slean made of whole packages goes where this one built modules. (Not
/// before: whoever stops the first build after an upgrade and goes back finds what was there.)
pub(super) fn ended_well() {
    let into = std::mem::take(&mut *BUILT_INTO.lock().unwrap_or_else(|e| e.into_inner()));
    for dir in into {
        slean_pack::held::remove_others(&dir);
    }
}

/// The `.slean` path `lean -o` writes module `m` to in native mode, in place of its `.olean`.
pub fn output_file(olean: &FilePath) -> FilePath {
    slean_lean::data::util::path::part_beside(olean, Part::Slean)
}

/// Module `m`'s own `.slean` is about to go ([`slean_pack::install::let_go`]). (Lake before v4.36.0 has just read there which hashes a
/// build that fails is to leave.)
pub fn let_go(m: &Obj) {
    slean_pack::install::let_go(&path(&output_file(&md::olean_file(m.clone()))));
}

/// What an earlier build may have left of the module whose first `.olean` file would be `olean`, and its setup file `setup`,
/// which a native build removes before it writes the module's `.slean`: the files of the `parts` that this will hold, and
/// what stock Lake wrote of its builds. While one of these is there, the `.slean` isn't the module
/// (`slean_pack::held::own_by`).
pub fn left_of_before(olean: &FilePath, setup: &FilePath, parts: &[Part]) -> Vec<PathBuf> {
    let (olean, setup) = (path(olean), path(setup));
    let mut files = vec![Part::Trace.beside(&olean), setup];
    for part in parts {
        let file = part.beside(&olean);
        files.push(file.with_added_extension("hash"));
        files.push(file);
    }
    files
}

/// For whoever reads module `m`, whose own `.slean` is there: where its setup file is, unless they look there anyway
/// (`slean_pack::held::setup_at`).
pub fn say_where_the_setup_is(m: &Obj) -> std::io::Result<()> {
    let (olean, setup) = (md::olean_file(m.clone()), md::setup_file(m.clone()));
    let Some((file, says)) = slean_pack::held::setup_at(&path(&olean), &path(&setup)) else {
        return Ok(());
    };
    if crate::plan::obs::read_to_string(&file).is_ok_and(|said| said == says) {
        return Ok(());
    }
    crate::plan::obs::create_dir_all(file.parent().unwrap_or(&file))?;
    crate::plan::obs::mutate("write", &file);
    std::fs::write(&file, says)
}

/// The hashes of the parts ([`Part::LEVELS`]) of module `m`, held at `held`, as Lake's `u64` hashes. A module's own pack
/// records them itself (the trace may be that of the build before: Lake writes the new one after this). For a module of
/// its package's pack they are in the trace that the install wrote with it. Where neither says them, or the build believes
/// no record (`trust` is false: `lake build --rehash`), the parts are made from the pack, and hashed. (Of a package's
/// pack a module's record is believed by `--rehash` too: its modules are one file with one content id, and making the
/// files of one takes as long as thawing them all.)
pub fn part_hashes(m: &Obj, held: &Held, trust: bool) -> Result<HashMap<Part, PartHash>, String> {
    let recorded = match held {
        Held::Own(_) if !trust => None,
        Held::Own(_) => slean_pack::held::part_hashes(held)
            .map(|t| t.into_iter().map(|(p, h)| (p, PartHash::new(h))).collect()),
        Held::Package(..) => recorded_part_hashes(&path(&md::trace_file(m.clone()))),
    };
    if let Some(recorded) = recorded {
        return Ok(recorded);
    }
    // Decoding runs on a thread of its own, outside the build's workers: a decoder using rayon's
    // pool from a worker that is one of its threads may run another build job meanwhile, one that
    // waits for this one (a deadlock when the workers were rayon's: Lake's tests/lake/tests/trace,
    // a numeric trace).
    let files = slean_base::sync::scope(|s| {
        s.spawn(|| slean_pack::held::module_files(held))
            .join()
            .map_err(|_| "decoding panicked".to_string())
    })??;
    let found: HashMap<Part, u64> = files
        .iter()
        .map(|(p, b)| (*p, crate::build::trace::of_bytes(b)))
        .collect();
    // (as stock Lake writes a file's `.hash` again. A build that puts another pack in this one's place meanwhile gets these
    // hashes, and builds the module again next time.)
    if let (Held::Own(pack), Some(said)) = (held, slean_pack::held::part_hashes(held)) {
        let is = |(p, h): &(Part, u64)| (*p, found.get(p).copied().unwrap_or(*h));
        let now: Vec<_> = said.iter().map(is).collect();
        if now != said {
            slean_pack::held::record_part_hashes(pack, &now)?;
        }
    }
    let of = |(p, h)| (p, PartHash::new(h));
    Ok(found.into_iter().map(of).collect())
}

/// The hashes of a module's parts as the trace in the file `trace` records them, among its outputs (`o`, `rs`, `r`).
fn recorded_part_hashes(trace: &Path) -> Option<HashMap<Part, PartHash>> {
    let outputs = crate::build::common::recorded_outputs(trace)?;
    let parts = PartHash::of_outputs(&outputs, &["rs", "r"])?;
    Some(parts.into_iter().collect())
}

/// spec 017 FR45: module `m`'s own `.slean`, when it is held in its own file (not in a store,
/// which a CDN install fills).
pub fn own_file(m: &Obj) -> Option<PathBuf> {
    match held(m)?.0 {
        Held::Own(p) => Some(p),
        Held::Package(..) => None,
    }
}

/// spec 031 FR60 (DIFFERENCES.md: Lake's artifact cache holds `.slean` files): the artifact cache's
/// copy, in its artifact directory `dir`, of a module held in its own `.slean`: named by the hash of
/// the whole module, so that each version of it has a file of its own, and by the slean build that
/// wrote it (spec 031 FR128), whose pack another build may not read.
pub fn cached_file(dir: &Path, module: &ModuleHash) -> PathBuf {
    let stem = format!("{module}.{}", slean_ir::jit::aot::build_id());
    Part::Slean.at(dir.join(stem))
}

/// `held`'s path as Lean's `FilePath`.
pub fn held_file(held: &Held) -> FilePath {
    FilePath::mk(LString::new(held.path().to_string_lossy().as_ref()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR60: two versions of a module with one public part and other private parts are two
    /// files of the artifact cache: named by the `.olean` part alone, the second was never saved and
    /// the first was restored in its place.
    #[test]
    fn cached_slean_files_are_named_by_all_their_parts() {
        let dir = Path::new("/c/artifacts");
        let version = |private: u64| {
            let outputs = format!(
                r#"{{"m":true,"o":["3e6e28f822f4d526.olean","0d41fd905f605c9f.olean.server",
                "{private:016x}.olean.private"],"rs":"a3ffc5d8d85b838c.ir.sig","r":"fca1cdad70b82118.ir",
                "i":"78d3bc6922cd13a4.ilean"}}"#
            );
            let outputs = crate::build::common::json_of(&outputs).unwrap();
            cached_file(dir, &ModuleHash::of_outputs(&outputs).unwrap())
        };
        assert_eq!(
            version(0x8b05),
            dir.join(format!(
                "3e6e28f822f4d526-0d41fd905f605c9f-0000000000008b05-a3ffc5d8d85b838c-\
                 fca1cdad70b82118-78d3bc6922cd13a4.{}.slean",
                slean_ir::jit::aot::build_id()
            ))
        );
        assert_ne!(version(0x8b05), version(0x8b06));
    }

    /// spec 017 FR45: the part hashes of a module of its package's pack are those that its trace records, and none are
    /// where there's no trace, another slean's (spec 017 FR73), or something else in its place.
    #[test]
    fn a_trace_says_the_hashes_of_its_module_s_parts() {
        let dir = std::env::temp_dir().join(format!("slean-parts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("M.trace");
        let trace = |outputs: &str| {
            format!(
                r#"{{"schemaVersion":"2025-09-10","depHash":"0000000000000009","inputs":[],"outputs":{outputs},
                "log":[],"synthetic":false}}"#
            )
        };
        assert!(recorded_part_hashes(&f).is_none(), "no trace");
        let good = trace(
            r#"{"m":true,"o":["0000000000000001.olean","0000000000000002.olean.server","0000000000000003.olean.private"],
            "rs":"0000000000000004.ir.sig","r":"0000000000000005.ir","i":"0000000000000006.ilean"}"#,
        );
        std::fs::write(&f, &good).unwrap();
        let p = recorded_part_hashes(&f).expect("recorded");
        for (part, n) in Part::LEVELS.into_iter().zip(1..) {
            assert_eq!(p[&part].lake(), n, "{part:?}");
        }
        assert_eq!(p.len(), 5);
        for other in [
            good.replacen('{', &format!("{{\"slean\": \"{}\",\n ", "0".repeat(32)), 1),
            trace("null"),
            trace(r#"{"o":["1.olean"]}"#),
            "9".into(),
            "{".into(),
        ] {
            std::fs::write(&f, &other).unwrap();
            assert!(recorded_part_hashes(&f).is_none(), "{other}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
