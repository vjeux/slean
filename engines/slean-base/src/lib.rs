//! slean's configuration surface (spec 007): where slean keeps its caches and its secret, read
//! from the environment in one place.
//!
//! - [`Cache`]: what slean keeps for its user, each a directory of `$XDG_CACHE_HOME/slean`, else
//!   `$HOME/.cache/slean`.
//! - [`secret_key`]: the keys that authenticate what slean reads back from its caches (import
//!   images, sealed shared libraries: spec 003 FR14), each derived for its purpose from one
//!   per-user secret kept apart from the caches, in [`config_root`]`/key`.
#![forbid(unsafe_code)]

/// spec 027 FR81: the sequences of variables of `grind`'s solver for associative operators.
pub mod ac;
/// spec 031 FR141: what another program answers that slean asks something.
pub mod asked;
/// spec 002 FR40: where Lean's `Std.HashMap` keeps an entry.
pub mod buckets;
pub mod c_number;
/// spec 007 FR1, FR9: what slean keeps for its user.
pub mod cache;
/// spec 002 FR29: which characters are letters of a name.
pub mod chars;
/// spec 015 FR98: the extensions that say what a module's code is.
pub mod code_exts;
pub mod compilers_names;
pub mod concurrency;
/// spec 017 FR50, FR54: the prefix tree of a module's names, as Lean 4.37 makes it.
pub mod const_trie;
pub mod crash;
/// spec 010 FR116: the one way to share out work.
pub mod desks;
pub mod env;
pub mod exit_code;
/// spec 011 FR32: what a file was, and which file it is.
pub mod file;
pub mod fsgate;
pub mod goes;
pub mod hash;
/// spec 001 FR5: which of the engine's numbers are heartbeats.
pub mod heartbeats;
pub mod imported;
/// spec 002 FR41: JSON as Lean reads and writes it.
pub mod install;
pub mod json;
pub mod layout;
pub mod lean_release;
pub mod lean_text;
/// Lean's linear polynomials in one block each, of `grind`'s solver for linear arithmetic over modules (spec 027 FR81).
pub mod linarith;
/// Lean's linear polynomials over the integers, of `grind`'s `cutsat`, `simp +arith` and what's proved by them (spec 027 FR81).
pub mod linear;
mod lru;
/// spec 017 FR73: the number of what this slean writes.
pub mod made;
/// spec 014 FR92: arithmetic on the magnitudes of big numbers.
pub mod mag;
pub mod mem;
pub mod modname;
/// spec 002 FR44: which name a text is.
pub mod names;
pub mod natives;
pub mod number;
/// spec 043 FR38: whether the number of a fresh name shows.
pub mod numbers;
/// spec 031 FR106: what the process observes, for a recorder.
pub mod observe;
/// spec 015 FR55: what a process has opened from files, each opened once.
pub mod open_cache;
pub mod os_error;
/// spec 044 FR48: which modules have a process of their own.
pub mod own_process;
pub mod panic;
pub mod part;
/// spec 031 FR106: slean-lake's `lake build` plans and their file.
pub mod plan_file;
/// spec 017 FR48: the proof-term cache's bodies whose elaboration printed.
pub mod printed;
pub mod quote;
/// spec 004 FR85: numbers at random, the same for a seed.
pub mod random;
/// Lean's `Rat` (spec 027 FR81).
pub mod rational;
/// spec 043 FR34: what a module's run asked its imports.
pub mod record;
pub mod regions;
/// spec 031 FR145: slean's releases as toolchains.
pub mod releases;
pub mod replace;
/// spec 035 FR10: the response files of the C compiler's driver.
pub mod response;
/// The monomials and polynomials of `grind`'s ring solver (spec 027 FR82).
pub mod ring;
pub mod scoped;
/// spec 003 FR28: a number that nothing else of the process has.
pub mod serial;
pub mod session_cache;
/// spec 010 FR117: a table that all threads come to.
pub mod shares;
pub mod slots;
/// spec 002 FR39: Lean's two sorts.
pub mod sort;
pub mod stack;
pub mod step;
/// spec 002 FR43: the symbols in C of Lean's names.
pub mod symbol;
pub mod sync;
/// spec 001 FR3: the word `data` of each universe level and each expression.
pub mod term_data;
pub mod term_objects;
/// spec 010 FR95: the threads that slean starts.
pub mod thread;
pub mod toolchain;
pub mod utf16;
/// spec 010 FR11: the bytes of a character.
pub mod utf8;
pub use cache::Cache;
pub use env::{LogTarget, debug, log, off, rechecking, tune};

/// std's `eprintln!`, for code a session may run: a thread that stops for good in the middle of it
/// doesn't keep the lock of the process's standard error (spec 044 FR10).
#[macro_export]
macro_rules! eprintln {
    ($($arg:tt)*) => {
        $crate::panic::write_stderr(::std::format!("{}\n", ::std::format_args!($($arg)*)).as_bytes())
    };
}

use std::ffi::OsString;
#[cfg(unix)]
use std::io::Read;
use std::io::Write;
use std::path::{Path, PathBuf};

/// `$<xdg>/slean`, else `$HOME/<fallback>/slean`, `var` reading the environment; an empty value
/// is no value (the XDG base directory rule). On Windows, also falls back to `%LOCALAPPDATA%`
/// (cache) / `%APPDATA%` (config) or `%USERPROFILE%/<fallback>` (spec 035 FR11).
fn user_dir(
    value: impl Fn(env::Var) -> Option<OsString>,
    xdg: env::Var,
    fallback: &str,
) -> Option<PathBuf> {
    let set = |var| value(var).filter(|v| !v.is_empty()).map(PathBuf::from);
    let base = set(xdg).or_else(|| set(env::HOME).map(|h| h.join(fallback)));
    #[cfg(windows)]
    let base = base
        .or_else(|| {
            let windows = if xdg.name == env::XDG_CACHE_HOME.name {
                env::LOCALAPPDATA
            } else {
                env::APPDATA
            };
            set(windows)
        })
        .or_else(|| set(env::USERPROFILE).map(|h| h.join(fallback)));
    base.map(|d| own_in(&d))
}

/// slean's own directory in `dir`, where each program of the user's has one.
fn own_in(dir: &Path) -> PathBuf {
    dir.join("slean")
}

/// spec 017 FR44, spec 007 DEC-3: `SLEAN_PACK=0` (`--olean`): modules are read from `.olean` files
/// only, never from a pack.
pub fn olean_only() -> bool {
    static O: crate::sync::OnceLock<bool> = crate::sync::OnceLock::new();
    *O.get_or_init(|| packs_off(env::SLEAN_PACK.get().as_deref()))
}

/// spec 007 DEC-3: whether `SLEAN_PACK`'s value `v` turns slean's packs off (`0`, `off` or
/// `false`): Lean's and Lake's loose files, as stock Lean writes them.
pub fn packs_off(v: Option<&std::ffi::OsStr>) -> bool {
    v.and_then(|v| v.to_str())
        .is_some_and(|v| matches!(v, "0" | "off" | "false"))
}

/// The root of slean's own configuration: `$XDG_CONFIG_HOME/slean`, else `$HOME/.config/slean`
/// (`None` with neither).
pub fn config_root() -> Option<PathBuf> {
    user_dir(env::Var::get, env::XDG_CONFIG_HOME, ".config")
}

/// A key: 32 bytes.
pub type Key = [u8; 32];

/// `LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE`: the default of the option `interpreter.prefer_native`. Lean's C++ registers
/// it, so no option object holds it (spec 002 FR42).
pub const INTERPRETER_PREFERS_NATIVE: bool = true;

/// The purpose of the key that seals what lies elsewhere than in a cache ([`Cache::key`]): a snapshot, a shared library.
pub const SEAL_KEY: &str = "slean 2026-12-14 shared library seal";

/// Where the seal of `file` is.
pub fn seal_path(file: &Path) -> PathBuf {
    let mut s = file.as_os_str().to_owned();
    s.push(".seal");
    PathBuf::from(s)
}

/// The name of a user's secret, in the directory where it is.
const SECRET: &str = "key";

/// Where this user's secret lives: [`config_root`]`/key` (tests keep their own through
/// `XDG_CONFIG_HOME`).
pub fn key_path() -> Option<PathBuf> {
    config_root().map(|c| c.join(SECRET))
}

/// spec 007 FR2: the key of `purpose` ([`SEAL_KEY`], [`Cache::key`]), derived from this user's
/// secret, which is made when there is none (32 bytes of the system's randomness, readable by
/// its owner only). Keys of different purposes are unrelated, so that what one authenticates
/// never passes for another's.
pub fn secret_key(purpose: &str) -> Result<Key, String> {
    let path = key_path().ok_or("no place for slean's key: neither XDG_CONFIG_HOME nor HOME")?;
    secret_at(&path, true).map(|s| derive(purpose, &s))
}

/// [`secret_key`] of a secret of its own in `dir`, a directory that nobody but this user can read: for what is
/// kept there alone.
pub fn secret_key_in(dir: &Path, purpose: &str) -> Result<Key, String> {
    secret_at(&dir.join(SECRET), true).map(|s| derive(purpose, &s))
}

/// The key of `purpose` when this user's secret already exists (a reader with nothing to check
/// without one); `None` without it, or when it is refused ([`secret_key`]).
pub fn existing_secret_key(purpose: &str) -> Option<Key> {
    secret_at(&key_path()?, false)
        .ok()
        .map(|s| derive(purpose, &s))
}

fn derive(purpose: &str, secret: &Key) -> Key {
    blake3::derive_key(purpose, secret)
}

/// The secret at `path`, made first when `make` and there is none. A secret others can read or
/// write is refused: whoever reads it could forge what it authenticates.
fn secret_at(path: &Path, make: bool) -> Result<Key, String> {
    if make && !path.exists() {
        make_secret(path)?;
    }
    let p = path.display();
    let meta = std::fs::metadata(path).map_err(|e| format!("{p}: {e}"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = meta.permissions().mode();
        if mode & 0o077 != 0 {
            return Err(format!(
                "{p}: slean's key is readable or writable by others (mode {:o}); refusing it",
                mode & 0o777
            ));
        }
    }
    #[cfg(not(unix))]
    let _ = meta;
    let bytes = std::fs::read(path).map_err(|e| format!("{p}: {e}"))?;
    bytes
        .try_into()
        .map_err(|_| format!("{p}: slean's key is 32 bytes"))
}

/// Writes a new secret at `path`, whole, unless another process just did: that one's is everybody's then.
fn make_secret(path: &Path) -> Result<(), String> {
    let dir = path.parent().ok_or("slean's key path has no directory")?;
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder
        .create(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut secret = [0u8; 32];
    #[cfg(unix)]
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut secret))
        .map_err(|e| format!("/dev/urandom: {e}"))?;
    #[cfg(windows)]
    getrandom::fill(&mut secret).map_err(|e| format!("system randomness: {e}"))?;
    let made = replace::New::private(path).and_then(|mut new| {
        new.write_all(&secret)?;
        new.put_first()
    });
    made.map_err(|e| format!("{}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR96: slean-base's tests are compiled optimized, and with every check that a test's build has: debug assertions, and a sum past the
    /// largest word is a panic.
    #[test]
    fn the_arithmetic_is_tested_with_its_checks() {
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/../../Cargo.toml");
        let manifest = std::fs::read_to_string(manifest).expect("the workspace's Cargo.toml");
        let ours = manifest
            .split("\n[profile.dev.package.slean-base]\n")
            .nth(1);
        let ours = ours.expect("Cargo.toml has [profile.dev.package.slean-base]");
        let section = ours.lines().take_while(|l| !l.starts_with('['));
        assert_eq!(
            section
                .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
                .collect::<Vec<_>>(),
            ["opt-level = 2"]
        );
        assert!(cfg!(debug_assertions), "debug assertions");
        let past = std::panic::catch_unwind(|| std::hint::black_box(u64::MAX) + 1);
        assert!(past.is_err(), "a sum past the largest word is no panic");
    }

    fn given<'a>(vars: &'a [(&'a str, &'a str)]) -> impl Fn(env::Var) -> Option<OsString> + 'a {
        move |var| {
            vars.iter()
                .find(|(n, _)| *n == var.name)
                .map(|(_, v)| OsString::from(v))
        }
    }

    /// spec 007 FR1: the cache root is `$XDG_CACHE_HOME/slean`, else `$HOME/.cache/slean`; an
    /// empty variable counts as unset; with neither there is none.
    #[test]
    fn the_cache_root_follows_xdg_then_home() {
        let root = |vars: &[(&str, &str)]| user_dir(given(vars), env::XDG_CACHE_HOME, ".cache");
        assert_eq!(
            root(&[("XDG_CACHE_HOME", "/c"), ("HOME", "/h")]),
            Some(PathBuf::from("/c/slean"))
        );
        assert_eq!(
            root(&[("HOME", "/h")]),
            Some(PathBuf::from("/h/.cache/slean"))
        );
        assert_eq!(
            root(&[("XDG_CACHE_HOME", ""), ("HOME", "/h")]),
            Some(PathBuf::from("/h/.cache/slean"))
        );
        assert_eq!(root(&[("HOME", "")]), None);
        assert_eq!(root(&[]), None);
    }

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-config-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        d
    }

    /// spec 007 FR2: the secret is made once (owner-only, 32 bytes) and read back the same;
    /// each purpose gets its own key from it; a reader that may not make one finds none.
    #[test]
    fn one_secret_gives_each_purpose_its_own_key() {
        let d = scratch("secret");
        let path = d.join("config/slean/key");
        assert!(secret_at(&path, false).is_err(), "no secret yet, none made");
        let s = secret_at(&path, true).unwrap();
        assert_eq!(
            secret_at(&path, false).unwrap(),
            s,
            "read back, not made again"
        );
        assert_eq!(std::fs::read(&path).unwrap().len(), 32);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&path).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
        }
        let validated = derive("another purpose", &s);
        let seal = derive(SEAL_KEY, &s);
        assert_ne!(validated, seal);
        assert_ne!(validated, s);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 007 FR2: a secret others can read, or one of the wrong length, is refused.
    #[cfg(unix)]
    #[test]
    fn a_secret_others_can_read_is_refused() {
        use std::os::unix::fs::PermissionsExt;
        let d = scratch("refused");
        std::fs::create_dir_all(&d).unwrap();
        let path = d.join("key");
        std::fs::write(&path, [7u8; 32]).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
        let e = secret_at(&path, true).unwrap_err();
        assert!(e.contains("readable or writable by others"), "{e}");
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert_eq!(secret_at(&path, false).unwrap(), [7u8; 32]);
        std::fs::write(&path, [7u8; 16]).unwrap();
        assert!(secret_at(&path, false).unwrap_err().contains("32 bytes"));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR77: a secret is made whatever a process that was killed while it made one has left, also one with the same
    /// number, as the first process of each container has. Red first: the name that it wrote under was made of the
    /// process's number and the thread's, a file there was taken for the finished secret, and there was none.
    #[test]
    fn a_secret_is_made_whatever_a_killed_process_left() {
        let d = scratch("left");
        std::fs::create_dir_all(&d).unwrap();
        let (process, thread) = (std::process::id(), std::thread::current().id());
        std::fs::write(d.join(format!(".key.{process}.{thread:?}")), [7u8; 5]).unwrap();
        let path = d.join("key");
        let secret = secret_at(&path, true).unwrap();
        assert_eq!(secret_at(&path, false).unwrap(), secret);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 007 FR2: threads that make the secret at once all get the same one.
    #[test]
    fn concurrent_first_uses_agree_on_one_secret() {
        let d = scratch("race");
        let path = d.join("key");
        let keys: Vec<Key> = crate::sync::scope(|s| {
            let hs: Vec<_> = (0..8)
                .map(|_| s.spawn(|| secret_at(&path, true).unwrap()))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(keys.windows(2).all(|w| w[0] == w[1]));
        let _ = std::fs::remove_dir_all(&d);
    }
}

#[cfg(test)]
mod pack_tests {
    /// spec 007 DEC-3: `SLEAN_PACK` turns slean's packs off with `0`, `off` or `false`; unset or
    /// any other value keeps them on (the default).
    #[test]
    fn slean_pack_turns_packs_off_with_0_off_or_false() {
        use std::ffi::OsStr;
        for v in ["0", "off", "false"] {
            assert!(super::packs_off(Some(OsStr::new(v))), "{v}");
        }
        for v in ["1", "on", "true", ""] {
            assert!(!super::packs_off(Some(OsStr::new(v))), "{v}");
        }
        assert!(!super::packs_off(None));
    }
}

/// The test `test` (the caller's full name) in a process of its own, for a test of what a process
/// shares: the panic hook, which ends the process at any panic it is not told of, or the count of
/// the threads that wait. `None` in that process, where the test goes on; in the tests' own, what
/// the other one said and how it ended.
#[cfg(test)]
fn alone(test: &str) -> Option<std::process::Output> {
    let alone = env::SLEAN_INTERNAL_TEST_ALONE;
    if alone.is_set() {
        return None;
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env(alone.name, "1")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(said.contains("running 1 test"), "no test {test}: {said}");
    Some(out)
}

/// Whether a test that passes [`alone`] is in the process of its own; the tests' own process has
/// its result when this is false.
#[cfg(test)]
fn goes_on_alone(test: &str) -> bool {
    let Some(out) = alone(test) else { return true };
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{test}: {said}");
    false
}
