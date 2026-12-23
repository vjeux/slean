//! spec 007 FR1, FR9, FR11: what slean keeps for its user, all of it said here once. A place in the cache root is only
//! given to a [`Cache`]: so whatever slean keeps says how much it may be, and by what it's believed when it's read again,
//! and `slean gc` ([`collect`]) knows it.

use crate::{Key, hash, lru};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// What slean keeps for its user.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    /// Proof terms, for whoever asks for them (`SLEAN_PROOF_CACHE`).
    Proofs,
    /// What the CDN gave, which is believed by the index's digests, and what that was unpacked to.
    Cdn,
    /// Raw copies of packs that can't be unpacked where they lie, as a toolchain's that nobody can write to.
    Packs,
    /// The libraries that give a user's plugin what it needs of Lean's binary and slean's library lacks.
    PluginShims,
    /// What an import reads of each module file, a log for each library.
    ModuleSummaries,
    /// Which versions of `.olean` files were found well-formed.
    CheckedOleans,
    /// Which modules a run loads in memory, and where they are.
    LoadLists,
    /// Who of this machine's builds runs how many modules now.
    Lanes,
    /// xtask's: Lean's core as the last toolchains here have it.
    DevCores,
}

/// How much a cache may be.
#[derive(Clone, Copy)]
enum Room {
    /// So many 17ths of what all of them may be together ([`total`]), unless this key of `SLEAN_TUNE` says how much.
    Share(u64, &'static str),
    /// So many bytes.
    Bytes(u64),
    /// Little, or whatever its owner leaves there: files with locks, and the last few of something.
    Its,
}

/// By what an entry is believed when it's read again. That it lies there says nothing: whoever can write to the user's
/// cache can put it there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Believed {
    /// By a seal under the key of this purpose ([`Cache::key`], spec 007 FR2): this user's slean wrote it.
    BySeal(&'static str),
    /// By its name, the digest of what it holds: who asks for it was told the name.
    ByName,
    /// By nothing: whoever reads it checks it as anybody's. (A proof goes to the kernel.)
    Checked,
    /// Nothing is read there that anything is decided by but how fast.
    Nothing,
}

struct About {
    /// Its directory in the cache root.
    dir: &'static str,
    room: Room,
    believed: Believed,
}

/// The parts of [`Room::Share`]. They're what all caches together may be: 4.25 GiB, unless `SLEAN_TUNE=cache-max-gb` says
/// another number.
const PARTS: u64 = 17;

impl Cache {
    pub const ALL: [Cache; 9] = [
        Cache::Proofs,
        Cache::Cdn,
        Cache::Packs,
        Cache::PluginShims,
        Cache::ModuleSummaries,
        Cache::CheckedOleans,
        Cache::LoadLists,
        Cache::Lanes,
        Cache::DevCores,
    ];

    const fn about(self) -> About {
        use Believed::{ByName, BySeal, Checked, Nothing};
        use Room::{Bytes, Its, Share};
        let (dir, room, believed) = match self {
            // (most of a Mathlib's build are proofs: 3.5 to 4 GB)
            Cache::Proofs => ("proofs", Share(12, "proof-cache-max-gb"), Checked),
            Cache::Cdn => (
                "cdn",
                Share(2, "cdn-max-bytes"),
                BySeal("slean 2026-12-23 what an object was unpacked to"),
            ),
            // (a core has 0.9 GB: those of the last two or three toolchains)
            Cache::Packs => (
                "packs",
                Bytes(3 << 30),
                BySeal("slean 2026-12-23 raw copy of a pack"),
            ),
            Cache::PluginShims => (
                "plugin-shims",
                Share(2, "plugin-shims-max-bytes"),
                BySeal("slean 2026-12-23 library for a plugin or a program"),
            ),
            Cache::ModuleSummaries => (
                "module-summaries",
                Share(1, "module-summaries-max-bytes"),
                BySeal("slean 2026-12-15 module summaries"),
            ),
            // (one slean's has at most 64 MiB)
            Cache::CheckedOleans => (
                "checked-oleans",
                Bytes(256 << 20),
                BySeal("slean 2026-12-14 validated olean record"),
            ),
            // (some hundred bytes a module)
            Cache::LoadLists => ("load-lists", Bytes(64 << 20), ByName),
            Cache::Lanes => ("lake-lanes", Its, Nothing),
            Cache::DevCores => ("dev-core", Its, Nothing),
        };
        About {
            dir,
            room,
            believed,
        }
    }

    /// Its name, which is its directory's in the cache root too.
    pub const fn name(self) -> &'static str {
        self.about().dir
    }

    pub const fn believed(self) -> Believed {
        self.about().believed
    }

    /// Its directory, which may not be there yet; `None` for a user without a home.
    pub fn dir(self) -> Option<PathBuf> {
        root().map(|r| r.join(self.name()))
    }

    /// Its directory where `XDG_CACHE_HOME` is `cache_home`: checks and tests give a run a home of its own and look there.
    pub fn dir_in(self, cache_home: &Path) -> PathBuf {
        crate::own_in(cache_home).join(self.name())
    }

    /// The key of its seals.
    pub fn key(self) -> Result<Key, String> {
        crate::secret_key(self.purpose()?)
    }

    /// The key of its seals in `dir`, a directory among the temporary files that is this user's alone, for one without a
    /// home (FR11): its secret is there too.
    pub fn key_in(self, dir: &Path) -> Result<Key, String> {
        crate::secret_key_in(dir, self.purpose()?)
    }

    fn purpose(self) -> Result<&'static str, String> {
        match self.believed() {
            Believed::BySeal(purpose) => Ok(purpose),
            _ => Err(format!("slean's {} have no seals", self.name())),
        }
    }

    /// How many bytes it may be; `None`: that's not for us to say.
    pub fn most(self) -> Option<u64> {
        self.most_of(total(), |key| tuned(key))
    }

    fn most_of(self, total: u64, tuned: impl Fn(&str) -> Option<u64>) -> Option<u64> {
        let most = match self.about().room {
            Room::Share(parts, key) => tuned(key).unwrap_or(total / PARTS * parts),
            Room::Bytes(most) => most,
            Room::Its => 0,
        };
        // (a user's 0 is no limit)
        (most > 0).then_some(most)
    }

    /// Keeps `dir`, where this cache is ([`Cache::dir`], or where the user or FR11 has it), within what it may be: what
    /// wasn't used for longest ([`mark_used`]) goes first, down to nine tenths of it, but never `keep`, nor what somebody may
    /// still be writing.
    pub fn trim(self, dir: &Path, keep: &[&Path]) {
        // (a proof is put in its place whole, whatever else is changed later)
        let young = match self {
            Cache::Proofs => Duration::ZERO,
            _ => lru::YOUNG,
        };
        if let Some(most) = self.most() {
            lru::evict(&self.entries(dir), most, young, keep);
        }
    }

    /// What goes or stays as one: a file, with its seal, or a directory in `dir`, but for the secret there ([`Cache::key_in`]).
    /// Of proofs, only what one's file may be called: the user says where they are (`SLEAN_PROOF_CACHE=<dir>`), and may have
    /// other things there.
    fn entries(self, dir: &Path) -> Vec<lru::Entry> {
        let mut all = lru::listed(dir);
        match self {
            Cache::Proofs => {
                let is_hex = |p: &Path, digits| named(p).is_some_and(|n| hash::is_hex(n, digits));
                all.retain(|d| is_hex(d, 2) && kind(d).is_some_and(|k| k.is_dir()));
                all = all.iter().flat_map(|d| lru::listed(d)).collect();
                let left = |p: &Path| named(p).is_some_and(crate::replace::is_part);
                all.retain(|p| is_hex(p, 62) || left(p));
                all.retain(|p| kind(p).is_some_and(|k| k.is_file()));
            }
            _ => all.retain(|p| named(p) != Some(crate::SECRET)),
        }
        lru::entries(all)
    }

    fn held(self, dir: &Path) -> u64 {
        self.entries(dir).iter().map(|e| e.bytes).sum()
    }
}

fn named(p: &Path) -> Option<&str> {
    p.file_name()?.to_str()
}

/// What is at `p`, a link being one.
fn kind(p: &Path) -> Option<std::fs::FileType> {
    Some(std::fs::symlink_metadata(p).ok()?.file_type())
}

/// How long the use of an entry stays noted: whoever uses it again before doesn't write it down.
const NOTED: Duration = Duration::from_secs(3600);

/// The entry at `path` of a cache is used now. When it was is the time of its seal, or its own where it has none: the times
/// of a sealed file tell which version of it was sealed.
pub fn mark_used(path: &Path) {
    let seal = crate::seal_path(path);
    let says = if seal.exists() { &seal } else { path };
    let Ok(file) = std::fs::File::options().write(true).open(says) else {
        return;
    };
    let now = SystemTime::now();
    let used = file.metadata().and_then(|m| crate::file::written(&m));
    let noted = |used| now.duration_since(used).is_ok_and(|ago| ago <= NOTED);
    if !used.is_ok_and(noted) {
        let _ = file.set_modified(now);
    }
}

/// What this key of `SLEAN_TUNE` says, a number of GiB (`…-gb`) or of bytes.
fn tuned(key: &str) -> Option<u64> {
    match key.ends_with("-gb") {
        true => crate::tune::<f64>(key)
            .filter(|g| g.is_finite() && *g >= 0.0)
            .map(|g| (g * (1u64 << 30) as f64) as u64),
        false => crate::tune(key),
    }
}

/// What all caches with a share may be together.
fn total() -> u64 {
    tuned("cache-max-gb").unwrap_or(PARTS << 28)
}

/// spec 007 FR1: the root of slean's caches: `$XDG_CACHE_HOME/slean`, else `$HOME/.cache/slean` (`None` with neither).
fn root() -> Option<PathBuf> {
    crate::user_dir(crate::env::Var::get, crate::env::XDG_CACHE_HOME, ".cache")
}

/// What slean kept there once and none reads any more, by its place in the cache root (`*`: and whatever begins so).
const GONE: &[&str] = &[
    // the relational database, and what was unpacked of it
    "db/",
    "hydrated/",
    "unpacked-db/",
    // images of imports, and of regions
    "images/",
    "regions/",
    // the IR of modules, up to 1.5
    "ir/",
    // library search's trees, up to 1.9 (spec 017 FR76)
    SEARCH_TREES,
    // Lake's snapshots of elaborations, its configurations and its jobs, up to 1.9
    "incr/",
    "lake-config/",
    "lake-jobs/",
    // the interpreter's functions across files, 1.8 and 1.9
    "xfile/",
    // `lean --version`'s answers, up to 1.7
    "lean-version*",
    // which `.olean` files were checked, up to 1.10
    "olean-validated-v*",
    // what a corpus run handed on, and how long it took, up to 1.3
    "delegated/",
    "durations/",
    // a download as `.olean` files, up to 1.10
    "cdn/hydrated/",
];

const SEARCH_TREES: &str = "exact-index/";

/// spec 017 FR76: whoever searches the library is who may have library search's trees of before, which held addresses.
pub fn remove_search_trees() {
    if let Some(root) = root() {
        let _ = lru::remove(&root.join(SEARCH_TREES.trim_end_matches('/')));
    }
}

/// The entries of the cache root `root` that no slean reads any more ([`GONE`]).
fn gone(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for name in GONE {
        let Some(begins) = name.strip_suffix('*') else {
            // (without the slash: a link would be followed)
            let path = root.join(name.trim_end_matches('/'));
            out.extend(path.exists().then_some(path));
            continue;
        };
        let all = std::fs::read_dir(root).into_iter().flatten().flatten();
        let of = |e: &std::fs::DirEntry| e.file_name().to_string_lossy().starts_with(begins);
        out.extend(all.filter(of).map(|e| e.path()));
    }
    out.sort();
    out
}

/// What [`collect`] found and did.
pub struct Collected {
    pub root: PathBuf,
    /// How much each cache held that was there, and holds now.
    pub held: Vec<(Cache, u64, u64)>,
    /// How many entries that no slean reads any more were removed, and what they held.
    pub removed: (usize, u64),
    pub errors: Vec<String>,
}

/// `slean gc` (spec 007 FR9): each cache within what it may be, and what no slean reads any more removed, with the secrets of
/// before FR2 from the user's configuration. `None` for a user without a home.
pub fn collect() -> Option<Collected> {
    let root = root()?;
    let mut old = gone(&root);
    if let Some(config) = crate::config_root() {
        let secrets = ["image-key", "seal.key", "olean-validated.key"];
        old.extend(
            secrets
                .map(|k| config.join(k))
                .into_iter()
                .filter(|p| p.exists()),
        );
    }
    let mut all = Collected {
        held: Vec::new(),
        removed: (0, 0),
        errors: Vec::new(),
        root,
    };
    for path in old {
        let bytes = lru::size(&path);
        match lru::remove(&path) {
            Ok(()) => all.removed = (all.removed.0 + 1, all.removed.1 + bytes),
            Err(e) => all.errors.push(format!("{}: {e}", path.display())),
        }
    }
    for cache in Cache::ALL {
        let dir = all.root.join(cache.name());
        let before = cache.held(&dir);
        if dir.is_dir() {
            cache.trim(&dir, &[]);
            all.held.push((cache, before, cache.held(&dir)));
        }
    }
    Some(all)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lru::tests::aged;

    /// spec 007 FR9: each cache has a place of its own, and what `slean gc` removes is none of theirs. Those with a share are
    /// together what all may be, 4.25 GiB: proofs 3, downloads and shims half a GiB each, and summaries the rest.
    #[test]
    fn each_cache_is_said_once_and_its_share_with_it() {
        let mut names: Vec<_> = Cache::ALL.iter().map(|c| c.name()).collect();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), Cache::ALL.len());
        let is_gone = |name: &str| {
            GONE.iter().any(|gone| match gone.strip_suffix('*') {
                Some(begins) => name.starts_with(begins),
                None => gone.trim_end_matches('/') == name,
            })
        };
        assert!(!names.iter().any(|n| is_gone(n)), "{names:?}");
        let total = PARTS << 28;
        let most = |c: Cache| c.most_of(total, |_| None);
        let shared = |c: &&Cache| matches!(c.about().room, Room::Share(..));
        let shares = Cache::ALL.iter().filter(shared);
        assert_eq!(shares.filter_map(|c| most(*c)).sum::<u64>(), total);
        assert_eq!(most(Cache::Proofs), Some(3 << 30));
        assert_eq!(most(Cache::Cdn), Some(1 << 29));
        assert_eq!(most(Cache::PluginShims), Some(1 << 29));
        assert_eq!(most(Cache::ModuleSummaries), Some(1 << 28));
        assert_eq!(most(Cache::Lanes), None);
        let zero = |key: &str| (key == "cdn-max-bytes").then_some(0);
        assert_eq!(Cache::Cdn.most_of(total, zero), None);
    }

    /// spec 007 FR2: no two caches' seals pass for each other's, nor for those of what lies elsewhere, and a cache without
    /// seals has no key.
    #[test]
    fn each_sealed_cache_has_a_purpose_of_its_own() {
        let mut purposes: Vec<_> = Cache::ALL.iter().filter_map(|c| c.purpose().ok()).collect();
        purposes.push(crate::SEAL_KEY);
        let sealed = purposes.len();
        purposes.sort_unstable();
        purposes.dedup();
        assert_eq!(purposes.len(), sealed);
        assert!(Cache::Proofs.key().is_err() && Cache::LoadLists.key().is_err());
    }

    /// spec 007 FR9: `slean gc` removes what no slean reads any more, and nothing else.
    #[test]
    fn what_no_slean_reads_is_found_and_nothing_else() {
        let root = std::env::temp_dir().join(format!("slean-gone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for cache in Cache::ALL {
            std::fs::create_dir_all(root.join(cache.name())).unwrap();
        }
        std::fs::write(root.join("cdn/a.slean"), b"x").unwrap();
        std::fs::write(root.join("somebody-else-s"), b"x").unwrap();
        assert_eq!(gone(&root), Vec::<PathBuf>::new());
        for name in GONE {
            let name = name.replace('*', "1.2-3");
            std::fs::create_dir_all(root.join(name)).unwrap();
        }
        std::fs::write(root.join("lean-version-7"), b"x").unwrap();
        assert_eq!(gone(&root).len(), GONE.len() + 1);
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 007 FR9: a cache is kept within what it may be, wherever it is; what's just been made stays.
    #[test]
    fn a_cache_is_kept_within_what_it_may_be() {
        let dir = std::env::temp_dir().join(format!("slean-trim-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let list = |i: u64| dir.join(format!("{i}"));
        for i in 0..5 {
            let f = std::fs::File::create(list(i)).unwrap();
            f.set_len(20 << 20).unwrap();
            drop(f);
            aged(&list(i), 600 - 60 * i);
        }
        // (the secret of a directory among the temporary files)
        std::fs::write(dir.join(crate::SECRET), [0; 32]).unwrap();
        aged(&dir.join(crate::SECRET), 9000);
        Cache::LoadLists.trim(&dir, &[&list(0)]);
        let left: Vec<u64> = (0..5).filter(|i| list(*i).exists()).collect();
        assert_eq!(left, [0, 4], "57.6 MiB is nine tenths of what it may be");
        assert_eq!(Cache::LoadLists.held(&dir), 40 << 20);
        assert!(dir.join(crate::SECRET).exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 007 FR9: a user's own files stay where they have their proofs (`SLEAN_PROOF_CACHE=<dir>`), whatever they're called.
    #[test]
    fn only_proofs_go_from_where_the_proofs_are() {
        let dir = std::env::temp_dir().join(format!("slean-proofs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let proof = "0123456789abcdef".repeat(4)[..62].to_string();
        let own = [
            "thesis/chapter1.tex",
            "ab/notes.txt",
            "ab/0123",
            "ABBA",
            &proof,
        ];
        let proofs = [
            format!("ab/{proof}"),
            "cd/.00000000000000ff.part".to_string(),
        ];
        for name in own.into_iter().chain(proofs.iter().map(String::as_str)) {
            let path = dir.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, b"x").unwrap();
            aged(&path, 60);
        }
        std::fs::create_dir_all(dir.join("ab").join(&proof.replace('0', "1"))).unwrap();
        let entries = Cache::Proofs.entries(&dir);
        let mut found: Vec<_> = entries.iter().map(|e| e.path.clone()).collect();
        found.sort();
        assert_eq!(found, proofs.map(|p| dir.join(p)));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 007 FR9: an entry's last use is noted once an hour, a sealed one's by its seal alone: the file's own times say which
    /// version of it was sealed.
    #[test]
    fn a_use_is_noted_beside_what_is_sealed() {
        let dir = std::env::temp_dir().join(format!("slean-used-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (plain, sealed) = (dir.join("plain"), dir.join("sealed"));
        let seal = crate::seal_path(&sealed);
        for (path, secs) in [(&plain, 7200), (&sealed, 7200), (&seal, 7200)] {
            std::fs::write(path, b"x").unwrap();
            aged(path, secs);
        }
        let ago = |p: &Path| {
            let written = crate::file::written(&std::fs::metadata(p).unwrap()).unwrap();
            written.elapsed().unwrap().as_secs()
        };
        mark_used(&plain);
        mark_used(&sealed);
        assert!(ago(&plain) < 600 && ago(&seal) < 600 && ago(&sealed) >= 7200);
        aged(&plain, 60);
        mark_used(&plain);
        assert!(ago(&plain) >= 600, "noted within the hour already");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
