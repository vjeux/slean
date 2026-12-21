//! spec 004 FR31, spec 035 FR8: the Lean core of a `cargo xtask slean` toolchain, `lib/lean/core.slean`
//! with no module file beside it (a release's layout), built from the vendored sources by a toolchain
//! of this tree once and taken from the user's cache after that. A cached core is keyed by what it is
//! built from: the sources, the Lean version, the library build's definition and the pack format,
//! not by the binary that built it, so a build whose Rust code alone changed takes it in under a
//! second; `--library-from-source` (a release's toolchain) builds it again with the new binary.

use std::path::{Path, PathBuf};

/// The core's package pack in a cache entry and in a toolchain's `lib/lean`: raw, so that no
/// toolchain unpacks it at its first read (spec 017 FR52's in-place unpacking is a compact pack's).
const PACK: &str = slean_pack::install::CORE;

/// How a toolchain got its core.
pub(crate) enum Got {
    /// Linked from the cache entry.
    Cached(PathBuf),
    /// Linked from a cache entry standing in for a missing one (spec 004 FR53: the smoke check's
    /// toolchain): the newest one of the same sources, headers and pack format, of its own core
    /// layout and library build if there is one (another compiler of the archives' objects built
    /// it), else of an earlier one.
    StandIn(PathBuf),
    /// Built from the sources by the toolchain, then kept in the cache entry.
    Built {
        entry: PathBuf,
        modules: usize,
        seconds: f64,
    },
}

/// The key of a core built from the vendored sources whose tree digest is `stdlib` (they are
/// checked against it before any build, `lean_src::vendored`) with C headers whose tree digest is
/// `headers` (the static archives' ABI): the Lean version, those digests, the pack format and the
/// CDN's revision (a core, like the CDN's packs, serves every binary of its pack revision: a change
/// that leaves older packs unreadable bumps one, spec 035 FR22), what the core pack holds
/// (`release::CORE_PACK_LAYOUT`), the library build's definition (this module's and
/// `library_src`'s code), and `compiler`, the tree digest of the compiler of the static archives'
/// objects (spec 017 FR64: slean-ir compiles them from the modules' IR, so a change to its code
/// generation is a change to the archives).
fn key_of(stdlib: &str, headers: &str, compiler: &str) -> String {
    let mut h = slean_base::hash::FNV1A_OFFSET;
    for part in [
        crate::lean_src::DEFAULT_LEAN_VERSION.as_bytes(),
        stdlib.as_bytes(),
        headers.as_bytes(),
        compiler.as_bytes(),
        &slean_pack::format::MAGIC,
        &slean_pack::format::REVISION.to_le_bytes(),
        &slean_pack::cdn::REVISION.to_le_bytes(),
        &crate::release::CORE_PACK_LAYOUT.to_le_bytes(),
        include_str!("library_src.rs").as_bytes(),
        include_str!("dev_core.rs").as_bytes(),
    ] {
        h = slean_base::hash::fnv1a(h, &(part.len() as u64).to_le_bytes());
        h = slean_base::hash::fnv1a(h, part);
    }
    format!("{h:016x}")
}

/// spec 004 FR53: what a core shares with every toolchain that reads it: the Lean version, the
/// vendored sources' and headers' digests, the pack format and the CDN's revision. [`key_of`] adds
/// what changes what a core holds but not whether it reads: the compiler of the archives' objects,
/// [`crate::release::CORE_PACK_LAYOUT`] (bumped for each elaborator change a core's modules show)
/// and the library build's definition.
fn sources_of(stdlib: &str, headers: &str) -> String {
    let mut h = slean_base::hash::FNV1A_OFFSET;
    for part in [
        crate::lean_src::DEFAULT_LEAN_VERSION.as_bytes(),
        stdlib.as_bytes(),
        headers.as_bytes(),
        &slean_pack::format::MAGIC,
        &slean_pack::format::REVISION.to_le_bytes(),
        &slean_pack::cdn::REVISION.to_le_bytes(),
    ] {
        h = slean_base::hash::fnv1a(h, &(part.len() as u64).to_le_bytes());
        h = slean_base::hash::fnv1a(h, part);
    }
    format!("{h:016x}")
}

/// The sources of the compiler of the static archives' objects (relative to the repository):
/// slean-ir's code generation (`jit`, whose `aot` writes ahead-of-time objects; `conv`, the passes
/// over a unit's IR before it, spec 046) and its object files (`exe_object`, `packobj`).
const COMPILER: [&str; 4] = [
    "engines/slean-ir/src/jit",
    "engines/slean-ir/src/conv",
    "engines/slean-ir/src/exe_object.rs",
    "engines/slean-ir/src/packobj.rs",
];

/// The tree digest of [`COMPILER`]'s files in the repository at `root`.
fn compiler_digest(root: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    for rel in COMPILER {
        let p = root.join(rel);
        if p.is_dir() {
            files.extend(
                crate::lean_src::files_on_disk(&p)?
                    .into_iter()
                    .map(|(name, bytes)| (format!("{rel}/{name}"), bytes)),
            );
        } else {
            let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            files.push((rel.to_string(), bytes));
        }
    }
    Ok(crate::lean_src::tree_digest(files))
}

/// The keys of the core of `toolchain`: [`key_of`] the vendored sources' digest, the toolchain's
/// headers' (`include`) and the archives' compiler's ([`compiler_digest`]); the same key without
/// the compiler, which every entry of those sources, headers and core layout shares ([`BASE`]);
/// and [`sources_of`] them, which entries of earlier layouts share too ([`SOURCES`]).
fn keys(toolchain: &Path) -> Result<(String, String, String), String> {
    let headers =
        crate::lean_src::tree_digest(crate::lean_src::files_on_disk(&toolchain.join("include"))?);
    let compiler = compiler_digest(&crate::util::repo_root())?;
    Ok((
        key_of(crate::lean_src::STDLIB_DIGEST, &headers, &compiler),
        key_of(crate::lean_src::STDLIB_DIGEST, &headers, ""),
        sources_of(crate::lean_src::STDLIB_DIGEST, &headers),
    ))
}

/// The key of the core of `toolchain` ([`keys`]).
fn key(toolchain: &Path) -> Result<String, String> {
    Ok(keys(toolchain)?.0)
}

/// The file of a cache entry naming its key without the compiler ([`keys`]): a smoke check's
/// toolchain takes the newest entry of its sources, headers and layout when its own compiler has
/// none.
const BASE: &str = "base-key";

/// The file of a cache entry naming [`sources_of`] its sources and headers ([`keys`]): a smoke
/// check's toolchain takes the newest entry of them when its layout has none.
const SOURCES: &str = "sources-key";

/// spec 004 FR53: the entry standing in for a missing one in `cache`: the newest whose key without
/// the compiler is `base` (another compiler of the archives' objects built it from the same sources
/// and headers, in the same pack format and layout), else the newest of the same `sources`, pack
/// format and CDN revision (an earlier core layout or library build: a core reads the same; what
/// it holds differs by the elaborator changes the layout's bumps record).
fn stand_in(cache: &Path, base: &str, sources: &str) -> Option<PathBuf> {
    newest_with(cache, BASE, base)
        .inspect(|e| keep_sources(e, sources))
        .or_else(|| newest_with(cache, SOURCES, sources))
}

/// Records `sources` in `entry` (its [`SOURCES`] file) when it has none: an entry kept before that
/// file existed, whose key (its own or its [`BASE`]) implies them, serves a later layout's smoke
/// check then (best effort: a cache another user owns stays as it is).
fn keep_sources(entry: &Path, sources: &str) {
    if !entry.join(SOURCES).exists() {
        let _ = std::fs::write(entry.join(SOURCES), sources);
    }
}

/// The newest entry of `cache` (by its pack's time) whose file `marker` holds `value`.
fn newest_with(cache: &Path, marker: &str, value: &str) -> Option<PathBuf> {
    let prefix = format!("{}-", crate::lean_src::DEFAULT_LEAN_VERSION);
    std::fs::read_dir(cache)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with(&prefix))
                && p.join(PACK).is_file()
                && std::fs::read_to_string(p.join(marker)).is_ok_and(|b| b.trim() == value)
        })
        .max_by_key(|p| {
            std::fs::metadata(p.join(PACK))
                .and_then(|m| m.modified())
                .ok()
        })
}

/// Whether a file of `lib/lean` (relative to it) belongs to the core: its pack, the static archives
/// users' programs link, and the modules' `.ilean` files. The toolchain's own libraries
/// (libleanshared, the static runtime) are its binary's, never a cached core's.
fn of_core(rel: &Path) -> bool {
    let name = rel.to_string_lossy();
    name == PACK
        || crate::library_src::STATIC_ARCHIVES.contains(&name.as_ref())
        || name.ends_with(".ilean")
}

/// `from` at `to` (replacing it): with `link`, a hard link (else a copy: another file system, or
/// Windows, whose read-only files a later build could not remove); without, a copy.
fn place(from: &Path, to: &Path, link: bool) -> Result<(), String> {
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    let _ = std::fs::remove_file(to);
    if !(link && !cfg!(windows) && std::fs::hard_link(from, to).is_ok()) {
        std::fs::copy(from, to)
            .map_err(|e| format!("{} -> {}: {e}", from.display(), to.display()))?;
    }
    Ok(())
}

/// The core's files of `from` (a `lib/lean`, or a cache entry) at the same paths in `to`: linked
/// (a toolchain taking an entry's) or copied (an entry made of a toolchain's, whose files are links
/// to the library build's own outputs, which Lake writes again).
fn transfer(from: &Path, to: &Path, link: bool) -> Result<usize, String> {
    let mut files = Vec::new();
    crate::util::walk(from, &mut files);
    let mut n = 0;
    for f in &files {
        let rel = f.strip_prefix(from).map_err(|e| e.to_string())?;
        if of_core(rel) {
            place(f, &to.join(rel), link)?;
            n += 1;
        }
    }
    Ok(n)
}

/// The files under `dir` made read-only (but on Windows, where a toolchain copies them): a cached
/// core's files are hard links in every toolchain that took them, so a write into one (a pack
/// written in place) fails rather than change them all.
fn read_only(dir: &Path) -> Result<(), String> {
    if cfg!(windows) {
        return Ok(());
    }
    let mut files = Vec::new();
    crate::util::walk(dir, &mut files);
    for f in &files {
        let mut perm = std::fs::metadata(f)
            .map_err(|e| format!("{}: {e}", f.display()))?
            .permissions();
        perm.set_readonly(true);
        std::fs::set_permissions(f, perm).map_err(|e| format!("{}: {e}", f.display()))?;
    }
    Ok(())
}

/// `lib` (a toolchain's `lib/lean`) without the files a library built from source left there
/// (`--library-from-source`: each module's `.slean` and `.ilean`, and its marker), which a core
/// beside them would leave read or stale; the directories they leave empty go too.
fn without_module_files(lib: &Path) -> Result<(), String> {
    let mut files = Vec::new();
    crate::util::walk(lib, &mut files);
    for f in &files {
        let name = f
            .file_name()
            .map(|n| n.to_string_lossy())
            .unwrap_or_default();
        if (name.ends_with(".slean") && name != PACK)
            || name.ends_with(".ilean")
            || name == crate::library_src::FROM_SOURCE
        {
            std::fs::remove_file(f).map_err(|e| format!("{}: {e}", f.display()))?;
        }
    }
    remove_empty_dirs(lib);
    Ok(())
}

/// Removes the empty directories under `dir` (not `dir` itself), deepest first.
fn remove_empty_dirs(dir: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() && !p.is_symlink() {
            remove_empty_dirs(&p);
            // fails, as it should, when the directory still holds a file
            let _ = std::fs::remove_dir(&p);
        }
    }
}

/// The cache entry of the core keyed `key`, in `cache` (the `dev-core` cache directory).
fn entry(cache: &Path, key: &str) -> PathBuf {
    cache.join(format!("{}-{key}", crate::lean_src::DEFAULT_LEAN_VERSION))
}

/// Installs the Lean core in `toolchain`'s `lib/lean`: from the user's cache when an entry of its key
/// is there, else built from the vendored sources with the toolchain (in `target/slean-library`),
/// packed into one raw pack in place of the modules' `.slean` files, and kept in the cache, published
/// whole (a temporary directory renamed into place: concurrent builds of one key keep the first).
/// With `any_compiler` (spec 004 FR53, the smoke check's toolchain), an entry of the same sources,
/// headers and pack format ([`stand_in`]) stands in for a missing one before any build, which
/// [`stood_in`] then names.
pub(crate) fn install(toolchain: &Path, any_compiler: bool) -> Result<Got, String> {
    let cache = slean_base::cache_dir("dev-core")
        .ok_or("no cache directory for the toolchain's core (XDG_CACHE_HOME, HOME)")?;
    install_in(toolchain, &cache, any_compiler)
}

/// The file beside `toolchain` naming the entry standing in for its core ([`install`]'s
/// `any_compiler`); none when its core is its own.
fn stand_in_file(toolchain: &Path) -> PathBuf {
    let name = toolchain
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    toolchain.with_file_name(format!("{name}.core-stand-in"))
}

/// spec 004 FR53: the entry standing in for `toolchain`'s core, if one does: its smoke check builds
/// the exact core when it fails with one.
pub(crate) fn stood_in(toolchain: &Path) -> Option<PathBuf> {
    std::fs::read_to_string(stand_in_file(toolchain))
        .ok()
        .map(|p| PathBuf::from(p.trim()))
}

fn install_in(toolchain: &Path, cache: &Path, any_compiler: bool) -> Result<Got, String> {
    let (key, base, sources) = keys(toolchain)?;
    let entry = entry(cache, &key);
    let lib = toolchain.join("lib/lean");
    let marker = stand_in_file(toolchain);
    let _ = std::fs::remove_file(&marker);
    without_module_files(&lib)?;
    if entry.join(PACK).is_file() {
        transfer(&entry, &lib, true)?;
        keep_sources(&entry, &sources);
        return Ok(Got::Cached(entry));
    }
    if any_compiler && let Some(other) = stand_in(cache, &base, &sources) {
        transfer(&other, &lib, true)?;
        std::fs::write(&marker, other.to_string_lossy().as_bytes())
            .map_err(|e| format!("{}: {e}", marker.display()))?;
        return Ok(Got::StandIn(other));
    }
    let src = crate::lean_src::ensure()?.join("src");
    let out = crate::util::repo_root().join("target/slean-library/4.36");
    let b = crate::library_src::build_and_install(toolchain, &src, &out)?;
    crate::release::core_pack_raw(toolchain)?;
    // Not a release's library (its per-module `.slean` files are packed): `release build` refuses it.
    let _ = std::fs::remove_file(lib.join(crate::library_src::FROM_SOURCE));
    // The modules' directories the packed files leave empty: a toolchain made from the entry has none.
    remove_empty_dirs(&lib);
    std::fs::create_dir_all(cache).map_err(|e| format!("{}: {e}", cache.display()))?;
    let tmp = cache.join(format!(".{key}.tmp.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    transfer(&lib, &tmp, false)?;
    std::fs::write(tmp.join(BASE), &base).map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::write(tmp.join(SOURCES), &sources).map_err(|e| format!("{}: {e}", tmp.display()))?;
    read_only(&tmp)?;
    if std::fs::rename(&tmp, &entry).is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
        if !entry.join(PACK).is_file() {
            return Err(format!("{}: the core could not be kept", entry.display()));
        }
    }
    // The toolchain's core is the entry's, as a later build's is.
    transfer(&entry, &lib, true)?;
    Ok(Got::Built {
        entry,
        modules: b.modules,
        seconds: b.seconds,
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    /// spec 004 FR31: a cached core is keyed by the vendored sources it is built from, the C
    /// headers its archives are compiled against and the sources of the compiler of the archives'
    /// objects (their digests): other sources, headers or compiler give another key, the same the
    /// same; and a toolchain whose key has an entry takes the core from it without a build (this
    /// test's toolchain has no `lake` to build with).
    #[test]
    fn a_core_is_keyed_by_its_sources_and_taken_from_the_cache() {
        let d = std::env::temp_dir().join(format!("slean-dev-core-hit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (cache, tc) = (d.join("cache"), d.join("tc"));
        let header = tc.join("include/lean/lean.h");
        std::fs::create_dir_all(header.parent().unwrap()).unwrap();
        std::fs::write(&header, "/* lean.h */\n").unwrap();
        let k = super::key(&tc).unwrap();
        let stdlib = crate::lean_src::STDLIB_DIGEST;
        assert_ne!(
            super::key_of("0000", "h", "c"),
            super::key_of(stdlib, "h", "c")
        );
        assert_ne!(
            super::key_of(stdlib, "h2", "c"),
            super::key_of(stdlib, "h", "c")
        );
        assert_ne!(
            super::key_of(stdlib, "h", "c2"),
            super::key_of(stdlib, "h", "c")
        );
        assert_eq!(
            super::key_of("0000", "h", "c"),
            super::key_of("0000", "h", "c")
        );
        // The compiler's digest reads its sources: a change to its code generation changes it.
        let root = crate::util::repo_root();
        let digest = super::compiler_digest(&root).unwrap();
        assert_eq!(super::compiler_digest(&root).unwrap(), digest);
        assert_eq!(digest.len(), 64);
        std::fs::write(&header, "/* lean.h, another ABI */\n").unwrap();
        assert_ne!(super::key(&tc).unwrap(), k);
        std::fs::write(&header, "/* lean.h */\n").unwrap();
        assert_eq!(super::key(&tc).unwrap(), k);
        let entry = super::entry(&cache, &k);
        for (rel, text) in [
            (super::PACK, "pack"),
            ("libInit.a", "init"),
            ("Init/Prelude.ilean", "ilean"),
        ] {
            let p = entry.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        let got = super::install_in(&tc, &cache, false).unwrap();
        assert!(matches!(got, super::Got::Cached(ref e) if *e == entry));
        let lib = tc.join("lib/lean");
        assert_eq!(
            std::fs::read_to_string(lib.join(super::PACK)).unwrap(),
            "pack"
        );
        assert_eq!(
            std::fs::read_to_string(lib.join("Init/Prelude.ilean")).unwrap(),
            "ilean"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR31: the core's key changes with every source of its archives' compiler, the
    /// passes over a unit's IR before code generation (`conv`, spec 046 FR3) included: a core
    /// cached by another compiler is never taken for this one's.
    #[test]
    fn the_compiler_digest_covers_the_passes_over_ir() {
        let d = std::env::temp_dir().join(format!("slean-dev-core-digest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        for (rel, text) in [
            ("engines/slean-ir/src/jit/mod.rs", "jit"),
            ("engines/slean-ir/src/conv/mv.rs", "conv"),
            ("engines/slean-ir/src/exe_object.rs", "exe"),
            ("engines/slean-ir/src/packobj.rs", "pack"),
        ] {
            let p = d.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        let before = super::compiler_digest(&d).unwrap();
        std::fs::write(d.join("engines/slean-ir/src/conv/mv.rs"), "conv, changed").unwrap();
        assert_ne!(super::compiler_digest(&d).unwrap(), before);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR31: a cached core is the core's files of `lib/lean` alone (its pack, the static
    /// archives and the `.ilean` files), never the toolchain's own libraries, copied into the entry
    /// and made read-only there; a toolchain takes them from the entry at the same paths, as links.
    #[test]
    fn a_cached_core_holds_the_cores_files_alone() {
        let d = std::env::temp_dir().join(format!("slean-dev-core-entry-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("tc/lib/lean");
        for (rel, text) in [
            (super::PACK, "pack"),
            ("libInit.a", "init"),
            ("libStd.a", "std"),
            ("Init/Prelude.ilean", "ilean"),
            ("libleanshared.so", "shared"),
            ("libslean_rt_static.a", "rt"),
        ] {
            let p = lib.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        let entry = d.join("entry");
        assert_eq!(super::transfer(&lib, &entry, false).unwrap(), 4);
        assert!(entry.join("Init/Prelude.ilean").is_file());
        assert!(!entry.join("libleanshared.so").exists());
        assert!(!entry.join("libslean_rt_static.a").exists());
        super::read_only(&entry).unwrap();
        let other = d.join("tc2/lib/lean");
        assert_eq!(super::transfer(&entry, &other, true).unwrap(), 4);
        // Linked, so as read-only as the entry: a write into a toolchain's core never reaches it.
        if cfg!(unix) {
            let ro = |p: &Path| std::fs::metadata(p).unwrap().permissions().readonly();
            assert!(ro(&other.join(super::PACK)) && ro(&other.join("Init/Prelude.ilean")));
        }
        // The files the entry was copied from (the library build's outputs) stay writable.
        assert!(
            !std::fs::metadata(lib.join(super::PACK))
                .unwrap()
                .permissions()
                .readonly()
        );
        assert_eq!(
            std::fs::read_to_string(other.join("Init/Prelude.ilean")).unwrap(),
            "ilean"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR31: a toolchain whose library was built from source (`--library-from-source`)
    /// takes a cached core in place of its modules' files: each module's `.slean` and `.ilean` and
    /// the marker go, with the directories they leave empty; the toolchain's own libraries stay.
    #[test]
    fn a_cached_core_replaces_a_library_built_from_source() {
        let d = std::env::temp_dir().join(format!("slean-dev-core-swap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (cache, tc) = (d.join("cache"), d.join("tc"));
        let header = tc.join("include/lean/lean.h");
        std::fs::create_dir_all(header.parent().unwrap()).unwrap();
        std::fs::write(&header, "/* lean.h */\n").unwrap();
        let entry = super::entry(&cache, &super::key(&tc).unwrap());
        std::fs::create_dir_all(&entry).unwrap();
        std::fs::write(entry.join(super::PACK), "pack").unwrap();
        let lib = tc.join("lib/lean");
        for (rel, text) in [
            ("Init/Prelude.slean", "module"),
            ("Init/Prelude.ilean", "ilean"),
            (crate::library_src::FROM_SOURCE, "key"),
            ("libleanshared.so", "shared"),
        ] {
            let p = lib.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        let got = super::install_in(&tc, &cache, false).unwrap();
        assert!(matches!(got, super::Got::Cached(_)));
        assert_eq!(
            std::fs::read_to_string(lib.join(super::PACK)).unwrap(),
            "pack"
        );
        assert!(!lib.join("Init").exists());
        assert!(!lib.join(crate::library_src::FROM_SOURCE).exists());
        assert!(lib.join("libleanshared.so").is_file());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 004 FR53: a smoke check's toolchain whose own core is not cached takes, before any build,
    /// the newest entry of its sources, headers and layout built by another compiler of the archives'
    /// objects (`base-key`), else the newest of its sources and headers of an earlier layout
    /// (`sources-key`); the entry standing in is named beside the toolchain (`stood_in`), and an
    /// entry of other headers is never taken (positive controls: other sources find none, and its
    /// own cached core leaves no stand-in named).
    #[test]
    fn a_smoke_check_takes_a_core_of_the_same_sources() {
        let d = std::env::temp_dir().join(format!("slean-dev-core-other-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (cache, tc) = (d.join("cache"), d.join("tc"));
        let header = tc.join("include/lean/lean.h");
        std::fs::create_dir_all(header.parent().unwrap()).unwrap();
        std::fs::write(&header, "/* lean.h */\n").unwrap();
        let (key, base, sources) = super::keys(&tc).unwrap();
        assert_ne!(key, base);
        assert_ne!(base, sources);
        let stdlib = crate::lean_src::STDLIB_DIGEST;
        let entry_of = |name: &str, markers: &[(&str, &str)], pack: &str| {
            let e = super::entry(&cache, name);
            std::fs::create_dir_all(&e).unwrap();
            std::fs::write(e.join(super::PACK), pack).unwrap();
            for (m, v) in markers {
                std::fs::write(e.join(m), v).unwrap();
            }
            e
        };
        // A core of these sources and headers of an earlier layout, and one of other headers.
        let earlier = entry_of(
            "an earlier layout's key",
            &[
                (super::BASE, "an earlier layout's base"),
                (super::SOURCES, &sources),
            ],
            "earlier layout's pack",
        );
        entry_of(
            &super::key_of(stdlib, "other headers", "c"),
            &[
                (super::BASE, &super::key_of(stdlib, "other headers", "")),
                (super::SOURCES, &super::sources_of(stdlib, "other headers")),
            ],
            "other headers' pack",
        );
        assert_eq!(
            super::stand_in(&cache, &base, &sources),
            Some(earlier.clone())
        );
        assert_eq!(
            super::stand_in(&cache, "no such base", "no such sources"),
            None
        );
        let got = super::install_in(&tc, &cache, true).unwrap();
        assert!(matches!(got, super::Got::StandIn(ref e) if *e == earlier));
        let lib = tc.join("lib/lean");
        assert_eq!(
            std::fs::read_to_string(lib.join(super::PACK)).unwrap(),
            "earlier layout's pack"
        );
        assert_eq!(super::stood_in(&tc), Some(earlier.clone()));
        // Another compiler's core of this layout comes first; kept before `sources-key`, it gains
        // that file.
        std::thread::sleep(std::time::Duration::from_millis(20));
        let other = entry_of(
            &super::key_of(stdlib, "h", "an older compiler"),
            &[(super::BASE, &base)],
            "older compiler's pack",
        );
        let got = super::install_in(&tc, &cache, true).unwrap();
        assert!(matches!(got, super::Got::StandIn(ref e) if *e == other));
        assert_eq!(super::stood_in(&tc), Some(other.clone()));
        assert_eq!(
            std::fs::read_to_string(other.join(super::SOURCES)).unwrap(),
            sources
        );
        // The markers are the entries', never the toolchain's.
        assert!(!lib.join(super::BASE).exists() && !lib.join(super::SOURCES).exists());
        // Its own core cached: no stand-in.
        entry_of(
            &key,
            &[(super::BASE, &base), (super::SOURCES, &sources)],
            "own pack",
        );
        assert!(matches!(
            super::install_in(&tc, &cache, true).unwrap(),
            super::Got::Cached(_)
        ));
        assert_eq!(super::stood_in(&tc), None);
        let _ = std::fs::remove_dir_all(&d);
    }
}
