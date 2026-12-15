//! Which daemon serves a client (spec 030 FR14): one per slean binary and Lean-relevant
//! environment. The key is a BLAKE3-128 digest of the binary's identity (its canonical path,
//! size, modification time and inode, so a rebuilt `slean` gets a new daemon) and of the
//! variables that Lean, Lake, slean and the libraries they run read: `LEAN*`, `LAKE*`, `ELAN*`,
//! `SLEAN_*` (but `SLEAN_DAEMON`, and the daemon's own `daemon-*` items of `SLEAN_TUNE`,
//! `SLEAN_LOG`, `SLEAN_OFF` and `SLEAN_DEBUG` except `daemon-fast`: spec 007), `CI`, `PATH`, `HOME`,
//! the toolchain and locale variables, and the names `SLEAN_TUNE=daemon-env-key=<A:B:…>` lists
//! (colon-separated). Other variables come from the environment the daemon started in, as in
//! Lean's language server: AI agents' harnesses set new values in every command they run (call
//! ids, tokens), which would otherwise start a daemon per command. `SLEAN_TUNE=daemon-env=all`
//! keys on every variable instead (but the shell's bookkeeping). When `LEAN_PATH` or
//! `LEAN_SRC_PATH` has a relative entry, the working directory is part of the key too (Lean
//! resolves them against it once, at start).

use std::ffi::{OsStr, OsString};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

fn os_bytes(s: &OsStr) -> std::borrow::Cow<'_, [u8]> {
    #[cfg(unix)]
    {
        std::borrow::Cow::Borrowed(s.as_bytes())
    }
    #[cfg(not(unix))]
    {
        match s.to_str() {
            Some(t) => std::borrow::Cow::Borrowed(t.as_bytes()),
            None => std::borrow::Cow::Owned(s.to_string_lossy().into_owned().into_bytes()),
        }
    }
}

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

/// The variables of `env` that make up the key, sorted.
pub fn key_env(env: impl Iterator<Item = (OsString, OsString)>) -> Vec<(OsString, OsString)> {
    let all: Vec<(OsString, OsString)> = env.collect();
    let tune = all
        .iter()
        .find(|(k, _)| k == "SLEAN_TUNE")
        .map(|(_, v)| v.as_os_str());
    let strict = slean_config::env::tune_in::<String>(tune, "daemon-env").as_deref() == Some("all");
    let extra: Vec<OsString> = slean_config::env::tune_in::<String>(tune, "daemon-env-key")
        .map(|v| {
            v.split(':')
                .filter(|s| !s.is_empty())
                .map(OsString::from)
                .collect()
        })
        .unwrap_or_default();
    let mut kept: Vec<(OsString, OsString)> = all
        .iter()
        .filter_map(|(k, v)| {
            let n_cow = os_bytes(k.as_os_str());
            let n = n_cow.as_ref();
            // Routing through the daemon does not change an answer.
            if n == b"SLEAN_DAEMON" {
                return None;
            }
            // The daemon's own knobs, but the one that changes how it answers (`daemon-fast`, spec
            // 030 FR18): spec 007's lists without their `daemon-*` items.
            if matches!(
                n,
                b"SLEAN_TUNE" | b"SLEAN_LOG" | b"SLEAN_OFF" | b"SLEAN_DEBUG"
            ) {
                let v = slean_config::env::retain_items(v, |item| {
                    !item.starts_with("daemon-") || item == "daemon-fast"
                })?;
                return Some((k.clone(), OsString::from(v)));
            }
            let keep = if strict {
                !matches!(n, b"PWD" | b"OLDPWD" | b"SHLVL" | b"_")
            } else {
                KEY_PREFIXES.iter().any(|p| n.starts_with(p))
                    || KEY_NAMES.contains(&n)
                    || extra.iter().any(|e| e == k)
            };
            keep.then(|| (k.clone(), v.clone()))
        })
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
    let id = slean_olean::archive::FileId::of_metadata(&meta);
    field(b"slean-daemon 1");
    field(&os_bytes(exe.as_os_str()));
    field(&id.size.to_le_bytes());
    field(&id.mtime.to_le_bytes());
    field(&(id.mtime_ns as i64).to_le_bytes());
    field(&id.ino.to_le_bytes());
    field(&id.dev.to_le_bytes());
    let env = key_env(env);
    let relative = env
        .iter()
        .any(|(k, v)| (k == "LEAN_PATH" || k == "LEAN_SRC_PATH") && has_relative_entry(v));
    for (k, v) in &env {
        field(&os_bytes(k.as_os_str()));
        field(&os_bytes(v.as_os_str()));
    }
    if relative {
        field(b"cwd");
        field(&os_bytes(cwd.as_os_str()));
    }
    let digest = h.finalize();
    Ok(digest.as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

/// spec 030 FR25: the directory of the daemons' sockets, locks and logs, which only this user can
/// reach ([`private_dir`]): [`daemon_dir_in`] of the process's environment.
pub fn daemon_dir() -> std::io::Result<PathBuf> {
    let dir = daemon_dir_in(&|k| std::env::var_os(k))?;
    private_dir(&dir)?;
    Ok(dir)
}

/// spec 030 FR25: where the daemons' sockets are, the environment read through `var`:
/// `SLEAN_TUNE=daemon-dir=<dir>`, else `$XDG_RUNTIME_DIR/slean`, else `$XDG_CACHE_HOME/slean/run`, else
/// `$HOME/.cache/slean/run` (never a predictable directory under `/tmp`, which another user could
/// create first); empty values count as unset.
pub fn daemon_dir_in(var: &dyn Fn(&str) -> Option<OsString>) -> std::io::Result<PathBuf> {
    let get = |k: &str| var(k).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(d) =
        slean_config::env::tune_in::<String>(var("SLEAN_TUNE").as_deref(), "daemon-dir")
            .filter(|d| !d.is_empty())
    {
        return Ok(PathBuf::from(d));
    }
    if let Some(d) = get("XDG_RUNTIME_DIR") {
        return Ok(d.join("slean"));
    }
    get("XDG_CACHE_HOME")
        .or_else(|| get("HOME").map(|h| h.join(".cache")))
        .or_else(|| get("LOCALAPPDATA"))
        .or_else(|| get("USERPROFILE").map(|h| h.join(".cache")))
        .map(|c| c.join("slean").join("run"))
        .ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::NotFound,
                "no XDG_RUNTIME_DIR, XDG_CACHE_HOME or HOME for the daemons' sockets",
            )
        })
}

/// spec 030 FR25: `dir` as a directory only this user can reach: created with mode 0700 (its
/// missing parents too) when it does not exist; refused when it is not a directory (a symbolic
/// link included) or another user owns it; its group and other permissions removed when it has
/// any.
pub fn private_dir(dir: &Path) -> std::io::Result<()> {
    let refuse = |why: &str| {
        Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "{}: {why}; not used for the daemons' sockets",
                dir.display()
            ),
        ))
    };
    let meta = match std::fs::symlink_metadata(dir) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let mut b = std::fs::DirBuilder::new();
            b.recursive(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                b.mode(0o700);
            }
            b.create(dir)?;
            std::fs::symlink_metadata(dir)?
        }
        Err(e) => return Err(e),
    };
    if !meta.is_dir() {
        return refuse("not a directory");
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if meta.uid() != nix::unistd::getuid().as_raw() {
            return refuse("owned by another user");
        }
        if meta.mode() & 0o077 != 0 {
            std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700))?;
        }
    }
    Ok(())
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
                    ("SLEAN_TUNE", "daemon-idle-secs=60"),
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
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("SLEAN_JIT", "0")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("ELAN_TOOLCHAIN", "x")],
            &[("LEAN_PATH", "/a:/b"), ("CI", "1"), ("LC_ALL", "C")],
            &[
                ("LEAN_PATH", "/a:/b"),
                ("CI", "1"),
                ("SLEAN_TUNE", "daemon-fast=full"),
            ],
        ] {
            assert_ne!(k, key(changed, "/x"), "{changed:?}");
        }
        // A variable the user names joins the key.
        let named = [
            ("LEAN_PATH", "/a:/b"),
            ("CI", "1"),
            ("SLEAN_TUNE", "daemon-env-key=MY_FLAG"),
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
                &[
                    ("LEAN_PATH", "/a:/b"),
                    ("SLEAN_TUNE", "daemon-env=all"),
                    extra,
                ],
                "/x",
            )
        };
        assert_ne!(
            strict(("AGENT_TOOL_CALL_ID", "1")),
            strict(("AGENT_TOOL_CALL_ID", "2"))
        );
        assert_eq!(strict(("PWD", "/1")), strict(("PWD", "/2")));
    }

    /// spec 030 FR25: the daemons' directory is `SLEAN_TUNE=daemon-dir`, else under `XDG_RUNTIME_DIR`,
    /// else under the user's cache directory, never under `/tmp`; empty values count as unset.
    #[test]
    fn daemon_dirs_are_the_users_own() {
        let dir = |vars: &[(&str, &str)]| {
            let vars: Vec<(String, String)> = vars
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect();
            daemon_dir_in(&move |k| {
                vars.iter()
                    .find(|(n, _)| n == k)
                    .map(|(_, v)| OsString::from(v))
            })
        };
        let all = [
            ("SLEAN_TUNE", "daemon-dir=/d"),
            ("XDG_RUNTIME_DIR", "/run/user/7"),
            ("XDG_CACHE_HOME", "/c"),
            ("HOME", "/h"),
        ];
        assert_eq!(dir(&all).unwrap(), PathBuf::from("/d"));
        assert_eq!(dir(&all[1..]).unwrap(), PathBuf::from("/run/user/7/slean"));
        assert_eq!(dir(&all[2..]).unwrap(), PathBuf::from("/c/slean/run"));
        assert_eq!(
            dir(&all[3..]).unwrap(),
            PathBuf::from("/h/.cache/slean/run")
        );
        assert_eq!(
            dir(&[
                ("SLEAN_TUNE", "daemon-dir="),
                ("XDG_RUNTIME_DIR", ""),
                ("HOME", "/h")
            ])
            .unwrap(),
            PathBuf::from("/h/.cache/slean/run")
        );
        assert!(dir(&[]).is_err());
    }

    /// spec 030 FR25: a missing daemons' directory is created with mode 0700, an existing one of
    /// this user loses its group and other permissions, and a file or a symbolic link in its place is
    /// refused.
    #[test]
    fn daemon_dirs_are_private() {
        use std::os::unix::fs::PermissionsExt;
        let root =
            std::env::temp_dir().join(format!("slean-daemon-private-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let mode = |p: &Path| std::fs::metadata(p).unwrap().permissions().mode() & 0o777;
        let fresh = root.join("a/b/run");
        private_dir(&fresh).unwrap();
        assert_eq!(mode(&fresh), 0o700);
        let open = root.join("open");
        std::fs::create_dir_all(&open).unwrap();
        std::fs::set_permissions(&open, std::fs::Permissions::from_mode(0o777)).unwrap();
        private_dir(&open).unwrap();
        assert_eq!(mode(&open), 0o700);
        let file = root.join("file");
        std::fs::write(&file, "x").unwrap();
        assert!(private_dir(&file).is_err());
        let link = root.join("link");
        std::os::unix::fs::symlink(&open, &link).unwrap();
        assert!(private_dir(&link).is_err());
        let _ = std::fs::remove_dir_all(&root);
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
