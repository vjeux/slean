//! Which daemon serves a client (spec 030 FR14): one per slean binary and Lean-relevant
//! environment. The key is a BLAKE3-128 digest of the binary's identity (its canonical path,
//! size, modification time and inode, so a rebuilt `slean` gets a new daemon) and of the
//! variables that Lean, Lake, slean and the libraries they run read: `LEAN*`, `LAKE*`, `ELAN*`,
//! `SLEAN_*` (but the daemon's own `SLEAN_DAEMON*`, except `SLEAN_DAEMON_FAST`), `CI`, `PATH`,
//! `HOME`, the toolchain and locale variables, and the names `SLEAN_DAEMON_ENV_KEY` lists
//! (comma-separated). Other variables come from the environment the daemon started in, as in
//! Lean's language server: AI agents' harnesses set new values in every command they run (call
//! ids, tokens), which would otherwise start a daemon per command. `SLEAN_DAEMON_ENV=all` keys on
//! every variable instead (but the shell's bookkeeping). When `LEAN_PATH` or `LEAN_SRC_PATH` has a
//! relative entry, the working directory is part of the key too (Lean resolves them against it
//! once, at start).

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// Prefixes of the variables in the key: Lean's, Lake's, elan's and slean's own, those of the
/// libraries Mathlib depends on (from their `IO.getEnv` calls), git's, locales and XDG paths.
const KEY_PREFIXES: &[&[u8]] = &[
    b"LEAN",
    b"LAKE",
    b"ELAN",
    b"SLEAN_",
    b"__LEAN",
    b"TRY_AT_EACH_STEP_",
    b"GIT_",
    b"LC_",
    b"XDG_",
];

/// Single variables in the key: Mathlib's `CI` (its `says` tactic), the search and home paths,
/// time zones, compilers and tools Lake and `#eval` code run, the locale, Lean's benchmark
/// switch.
const KEY_NAMES: &[&[u8]] = &[
    b"CI",
    b"PATH",
    b"HOME",
    b"HOMEPATH",
    b"HOMEDRIVE",
    b"USER",
    b"TMPDIR",
    b"TZ",
    b"TZDIR",
    b"LANG",
    b"CC",
    b"CXX",
    b"AR",
    b"CURL",
    b"LD_LIBRARY_PATH",
    b"LD_PRELOAD",
    b"MACOSX_DEPLOYMENT_TARGET",
    b"COMPARATOR_BWRAP",
    b"TEST_BENCH",
];

fn list(v: Option<&OsString>) -> Vec<OsString> {
    v.map(|v| {
        v.as_bytes()
            .split(|&b| b == b',')
            .filter(|s| !s.is_empty())
            .map(|s| OsStr::from_bytes(s).to_os_string())
            .collect()
    })
    .unwrap_or_default()
}

/// The variables of `env` that make up the key, sorted.
pub fn key_env(env: impl Iterator<Item = (OsString, OsString)>) -> Vec<(OsString, OsString)> {
    let all: Vec<(OsString, OsString)> = env.collect();
    let get = |name: &str| all.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let strict = get("SLEAN_DAEMON_ENV").is_some_and(|v| v == "all");
    let extra = list(get("SLEAN_DAEMON_ENV_KEY"));
    let mut kept: Vec<(OsString, OsString)> = all
        .iter()
        .filter(|(k, _)| {
            let n = k.as_bytes();
            // The daemon's own variables, but the one that changes how it answers (spec 030 FR18).
            if n.starts_with(b"SLEAN_DAEMON") && n != b"SLEAN_DAEMON_FAST" {
                return false;
            }
            if strict {
                return !matches!(n, b"PWD" | b"OLDPWD" | b"SHLVL" | b"_");
            }
            KEY_PREFIXES.iter().any(|p| n.starts_with(p))
                || KEY_NAMES.contains(&n)
                || extra.iter().any(|e| e == k)
        })
        .cloned()
        .collect();
    kept.sort();
    kept
}

/// Whether a search path variable has a relative entry.
fn has_relative_entry(v: &OsStr) -> bool {
    std::env::split_paths(v).any(|p| !p.as_os_str().is_empty() && p.is_relative())
}

/// The key of the daemon for the binary `exe`, the environment `env` (all variables) and the
/// working directory `cwd`: 32 hexadecimal digits.
pub fn daemon_key(
    exe: &Path,
    env: impl Iterator<Item = (OsString, OsString)>,
    cwd: &Path,
) -> std::io::Result<String> {
    let exe = std::fs::canonicalize(exe)?;
    let meta = std::fs::metadata(&exe)?;
    let mut h = blake3::Hasher::new();
    let mut field = |b: &[u8]| {
        h.update(&(b.len() as u64).to_le_bytes());
        h.update(b);
    };
    field(b"slean-daemon 1");
    field(exe.as_os_str().as_bytes());
    field(&meta.len().to_le_bytes());
    field(&meta.mtime().to_le_bytes());
    field(&meta.mtime_nsec().to_le_bytes());
    field(&meta.ino().to_le_bytes());
    field(&meta.dev().to_le_bytes());
    let env = key_env(env);
    let relative = env
        .iter()
        .any(|(k, v)| (k == "LEAN_PATH" || k == "LEAN_SRC_PATH") && has_relative_entry(v));
    for (k, v) in &env {
        field(k.as_bytes());
        field(v.as_bytes());
    }
    if relative {
        field(b"cwd");
        field(cwd.as_os_str().as_bytes());
    }
    let digest = h.finalize();
    Ok(digest.as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

/// The directory of the daemons' sockets, locks and logs: `SLEAN_DAEMON_DIR`, else
/// `$XDG_RUNTIME_DIR/slean-daemon`, else `/tmp/slean-daemon-<uid>`; created with mode 0700.
pub fn daemon_dir() -> std::io::Result<PathBuf> {
    let dir = if let Some(d) = std::env::var_os("SLEAN_DAEMON_DIR") {
        PathBuf::from(d)
    } else if let Some(d) = std::env::var_os("XDG_RUNTIME_DIR").filter(|d| !d.is_empty()) {
        PathBuf::from(d).join("slean-daemon")
    } else {
        PathBuf::from(format!(
            "/tmp/slean-daemon-{}",
            nix::unistd::getuid().as_raw()
        ))
    };
    if !dir.is_dir() {
        use std::os::unix::fs::DirBuilderExt;
        std::fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&dir)?;
    }
    Ok(dir)
}

/// The socket of the daemon with key `key` (its lock and log sit beside it).
pub fn socket_path(dir: &Path, key: &str) -> PathBuf {
    dir.join(format!("{key}.sock"))
}

/// The socket of the daemon for one import set (spec 030 FR14): `<key>.sock` for files that import
/// nothing but the prelude, `<key>-<part>.sock` for the others (`HeaderKey::socket_part`). A process
/// runs the initializers of the modules it imports once, and an extension an import registers is
/// unknown to the environments imported before it, so one daemon serves one import set.
pub fn socket_path_for(dir: &Path, key: &str, part: &str) -> PathBuf {
    if part.is_empty() {
        socket_path(dir, key)
    } else {
        dir.join(format!("{key}-{part}.sock"))
    }
}

/// The sockets of every daemon of the binary and environment with key `key`.
pub fn sockets_of(dir: &Path, key: &str) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut v: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                n.strip_prefix(key).is_some_and(|rest| {
                    rest == ".sock" || (rest.starts_with('-') && rest.ends_with(".sock"))
                })
            })
        })
        .collect();
    v.sort();
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    fn env(vars: &[(&str, &str)]) -> Vec<(OsString, OsString)> {
        vars.iter()
            .map(|(k, v)| (OsString::from(k), OsString::from(v)))
            .collect()
    }

    fn key(vars: &[(&str, &str)], cwd: &str) -> String {
        let exe = std::env::current_exe().unwrap();
        daemon_key(&exe, env(vars).into_iter(), Path::new(cwd)).unwrap()
    }

    /// spec 030 FR14: the key follows the variables Lean, Lake, slean and Mathlib read, not the
    /// daemon's controls, the shell's bookkeeping or an agent harness's per-command variables.
    #[test]
    fn keys_follow_the_lean_environment() {
        let base = [("LEAN_PATH", "/a:/b"), ("CI", "1")];
        let k = key(&base, "/x");
        assert_eq!(k.len(), 32);
        assert_eq!(k, key(&[("CI", "1"), ("LEAN_PATH", "/a:/b")], "/x"));
        assert_eq!(
            k,
            key(
                &[
                    ("LEAN_PATH", "/a:/b"),
                    ("CI", "1"),
                    ("PWD", "/y"),
                    ("OLDPWD", "/z"),
                    ("SHLVL", "3"),
                    ("SLEAN_DAEMON", "1"),
                    ("SLEAN_DAEMON_IDLE", "60"),
                    ("AGENT_TOOL_CALL_ID", "toolu_17"),
                    ("SESSION_TOKEN", "secret"),
                ],
                "/y"
            )
        );
        for changed in [
            &[("LEAN_PATH", "/a:/c"), ("CI", "1")][..],
            &[("LEAN_PATH", "/a:/b")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("HOME", "/h")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("PATH", "/bin")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("LAKE_HOME", "/l")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("SLEAN_RUST", "none")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("ELAN_TOOLCHAIN", "x")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("LC_ALL", "C")],
            &[
                ("LEAN_PATH", "/a:/b"),
                ("CI", "1"),
                ("SLEAN_DAEMON_FAST", "1"),
            ],
        ] {
            assert_ne!(k, key(changed, "/x"), "{changed:?}");
        }
        // A variable the user names joins the key.
        let named = [
            ("LEAN_PATH", "/a:/b"),
            ("CI", "1"),
            ("SLEAN_DAEMON_ENV_KEY", "MY_FLAG"),
        ];
        let with = |v: &str| {
            let mut e = named.to_vec();
            e.push(("MY_FLAG", v));
            key(&e, "/x")
        };
        assert_eq!(key(&named, "/x"), k);
        assert_ne!(with("1"), with("2"));
        // Strict mode: every variable.
        let strict = |extra: (&str, &str)| {
            key(
                &[("LEAN_PATH", "/a:/b"), ("SLEAN_DAEMON_ENV", "all"), extra],
                "/x",
            )
        };
        assert_ne!(
            strict(("AGENT_TOOL_CALL_ID", "1")),
            strict(("AGENT_TOOL_CALL_ID", "2"))
        );
        assert_eq!(strict(("PWD", "/1")), strict(("PWD", "/2")));
    }

    /// spec 030 FR14: a relative search path entry is resolved against the working directory
    /// when the daemon starts, so the directory joins the key.
    /// spec 030 FR14: a daemon's socket names its import set after the binary and environment's
    /// key; the prelude's has the key alone; every daemon of a key is found by it.
    #[test]
    fn sockets_name_the_import_set() {
        let d = std::env::temp_dir().join(format!("slean-daemon-sockets-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        assert_eq!(socket_path_for(&d, "k1", ""), d.join("k1.sock"));
        assert_eq!(socket_path_for(&d, "k1", "ab"), d.join("k1-ab.sock"));
        for f in [
            "k1.sock",
            "k1-ab.sock",
            "k1-cd.sock",
            "k12.sock",
            "k2-ab.sock",
            "k1.sock.log",
        ] {
            std::fs::write(d.join(f), "").unwrap();
        }
        assert_eq!(
            sockets_of(&d, "k1"),
            vec![
                d.join("k1-ab.sock"),
                d.join("k1-cd.sock"),
                d.join("k1.sock")
            ]
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn relative_search_paths_key_the_working_directory() {
        let abs = [("LEAN_PATH", "/a")];
        assert_eq!(key(&abs, "/x"), key(&abs, "/y"));
        let rel = [("LEAN_PATH", "/a:.lake/build/lib/lean")];
        assert_ne!(key(&rel, "/x"), key(&rel, "/y"));
        assert_eq!(key(&rel, "/x"), key(&rel, "/x"));
    }
}
