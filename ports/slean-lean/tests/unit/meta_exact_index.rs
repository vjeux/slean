//! Unit tests of `slean_lean::meta::exact_index`, moved from `src/meta/exact_index.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::closure::Closure;
use lean_obj::graph::Walk;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lean::compacted_region::{CompactedRegion, CompactedRegionApi};
use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironment};
use lean_types::{OptionApi, Prod, ProdApi};
use slean_lean::meta::exact_index::*;
use std::hash::{Hash, Hasher};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, SystemTime};

mod tests {
    use super::*;

    fn file(dir: &Path, name: &str, len: usize, age_secs: u64) -> PathBuf {
        let p = dir.join(name);
        std::fs::write(&p, vec![0u8; len]).unwrap();
        let t = SystemTime::now() - Duration::from_secs(age_secs);
        std::fs::File::options()
            .write(true)
            .open(&p)
            .unwrap()
            .set_modified(t)
            .unwrap();
        p
    }

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-exact-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 027 FR7: the least recently used indexes go first, never the one just saved, until
    /// the directory is under its budget; leftovers of saves that died go too.
    #[test]
    fn index_directories_keep_under_their_budget() {
        let d = scratch("evict");
        let a = file(&d, "s-a.exact", 100, 300);
        let b = file(&d, "s-b.exact", 50, 200);
        let c = file(&d, "t-c.exact", 10, 400);
        let old_lock = file(&d, "s-x.lock", 0, 3 * 3600);
        let new_tmp = file(&d, "s-y.tmp42", 5, 10);
        evict(&d, 70, &c);
        assert!(!a.exists() && b.exists() && c.exists());
        assert!(!old_lock.exists() && new_tmp.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 027 FR7, spec 007 FR9: the indexes and their slices share the directory's budget: the
    /// indexes within it first, the slices in what they leave (the least recently used go).
    #[test]
    fn indexes_and_slices_share_the_directory_budget() {
        let d = scratch("evict-all");
        let a = file(&d, "s-a.exact", 100, 300);
        let b = file(&d, "s-b.exact", 50, 200);
        std::fs::create_dir_all(d.join("slices")).unwrap();
        let s1 = file(&d.join("slices"), "1.slice", 40, 500);
        let s2 = file(&d.join("slices"), "2.slice", 40, 400);
        let s3 = file(&d.join("slices"), "3.slice", 40, 100);
        // 200 bytes: both indexes (150) stay, the slices keep 50 (the newest one)
        evict_all(&d, 200);
        assert!(a.exists() && b.exists());
        assert!(!s1.exists() && !s2.exists() && s3.exists());
        // 120 bytes: the older index goes, then the slices keep 70
        evict_all(&d, 120);
        assert!(!a.exists() && b.exists() && s3.exists());
        // 50 bytes: the remaining index fills it, no slice is left
        evict_all(&d, 50);
        assert!(b.exists() && !s3.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 027 FR7: by default a command-line run only reads the cache directory; a long-lived
    /// process (a server's file worker, `slean serve`) also saves there, under the smaller budget,
    /// abandoning an unfinished save when it exits; `1` or a directory saves in any process; no
    /// cache directory, no index.
    #[test]
    fn plain_cli_runs_never_save() {
        let cache = || Some(PathBuf::from("/cache/slean/exact-index"));
        let cli = decide(None, false, cache()).unwrap();
        assert_eq!(cli.dir, PathBuf::from("/cache/slean/exact-index"));
        assert!(!cli.saves);
        assert_eq!(decide(Some(""), false, cache()).unwrap().saves, false);
        let server = decide(None, true, cache()).unwrap();
        assert!(server.saves && server.abandons && server.max_bytes == 5 << 30);
        let asked = decide(Some("1"), false, cache()).unwrap();
        assert!(asked.saves && !asked.abandons && asked.max_bytes == 20 << 30);
        let dir = decide(Some("/tmp/ix"), true, cache()).unwrap();
        assert!(dir.dir == PathBuf::from("/tmp/ix") && dir.saves && dir.abandons);
        assert_eq!(decide(None, false, None), None);
    }

    /// spec 027 FR7: the long-lived processes, which save by default, are the language server's
    /// processes (the session server that runs its file workers' elaboration on Linux among them),
    /// `slean serve` and the REPL's server and workers; a command-line run, even one a session
    /// server started with `--idle` runs, is not.
    #[test]
    fn the_language_servers_session_server_is_long_lived() {
        let args = |a: &[&str]| a.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(long_lived_args(&args(&[
            "lean",
            "--slean-session-server",
            "/run/s.sock"
        ])));
        assert!(long_lived_args(&args(&["lean", "--worker", "f.lean"])));
        assert!(long_lived_args(&args(&["lean", "--server"])));
        assert!(long_lived_args(&args(&["slean", "serve"])));
        assert!(long_lived_args(&args(&[
            "slean",
            "repl",
            "--serve",
            "/run/r.sock"
        ])));
        assert!(long_lived_args(&args(&["slean", "repl", "--worker"])));
        assert!(!long_lived_args(&args(&[
            "lean",
            "--slean-session-server",
            "/run/s.sock",
            "--idle",
            "1800",
        ])));
        assert!(!long_lived_args(&args(&["lean", "f.lean"])));
        assert!(!long_lived_args(&args(&["lake", "build"])));
    }

    /// spec 027 FR7: saving an index removes the other indexes of its import set, and only them.
    #[test]
    fn saving_an_index_removes_its_sets_older_ones() {
        let d = scratch("set");
        let old = file(&d, "s1-k1.exact", 1, 10);
        let new = file(&d, "s1-k2.exact", 1, 0);
        let other = file(&d, "s2-k3.exact", 1, 10);
        remove_set(&d, "s1-", &new);
        assert!(!old.exists() && new.exists() && other.exists());
        std::fs::remove_dir_all(&d).unwrap();
    }
}
