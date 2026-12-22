//! spec 031 FR123: a workspace whose dependency packages a CDN install put in place (spec 035
//! FR22) takes the jobs of a table another workspace recorded with the same dependencies,
//! toolchain and settings (`jobs::capture_cdn`): Lake's walk of the dependencies' jobs (Mathlib's
//! 18,000, about 1.7 s on one thread) is answered from it, as a plan's jobs are (FR112). The
//! tables live in slean's cache, by the key of everything they depend on ([`key`]); the first
//! fresh workspace of a key records one.

use lean_obj::Obj;
use lean_types::init::system::file_path::FilePathApi as _;
use slean_base::sync::Mutex;
use std::path::{Path, PathBuf};

/// The table of this build's key, which it records when none was found or the one it took
/// lacked a key it fetched: the cache file and the workspace's root, and whether it took it.
static PENDING: Mutex<Option<(PathBuf, String, bool)>> = Mutex::new(None);

fn log(msg: &str) {
    super::record::log(msg);
}

/// The environment variables whose values a table depends on: those that change what Lake or
/// Lean build (spec 031 FR123; `PATH`, `HOME`, `TMPDIR`, `TERM`, `XDG_*` and slean's own
/// logging and fetching settings differ between workspaces without changing a job).
fn keyed_env(name: &str) -> bool {
    name.starts_with("LEAN_")
        || name.starts_with("LAKE_")
        || matches!(name, "ELAN_TOOLCHAIN" | "CC" | "SLEAN_PACK")
}

/// A package checkout's state, or why it is not one a table may answer for: its `HEAD` is the
/// manifest's revision and its tracked files are as committed (`git diff --quiet HEAD`).
fn clean_at(dir: &Path, rev: &str) -> Result<(), String> {
    let head = std::process::Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["rev-parse", "HEAD"])
        .output()
        .map_err(|e| format!("git: {e}"))?;
    let head = String::from_utf8_lossy(&head.stdout).trim().to_string();
    if head != rev {
        return Err(format!(
            "{} is at {head}, its manifest pins {rev}",
            dir.display()
        ));
    }
    let diff = std::process::Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["diff", "--quiet", "HEAD", "--"])
        .status()
        .map_err(|e| format!("git: {e}"))?;
    if !diff.success() {
        return Err(format!("{} has changes", dir.display()));
    }
    Ok(())
}

/// spec 031 FR123: the key of the tables `ws` may take, and its root; or why it may take none.
/// The key is of: slean's executable (its path, length, modification time and inode), the platform,
/// the workspace's packages in order (name and directory below the root) and its manifest's
/// entries for them; each dependency's CDN package pack (its content id), which its library
/// directory must hold alone (nothing built there since the install), and its checkout, at the
/// manifest's revision with no change; each Lake configuration's trace (the options its requirer
/// passed and its file's hash); and [`keyed_env`]'s variables.
fn key(ws: &Obj) -> Result<(String, String), String> {
    let root = crate::config::workspace::dir(ws)
        .to_string()
        .as_str()
        .to_string();
    if !root.starts_with('/') {
        return Err(format!("the workspace's directory {root} is not absolute"));
    }
    let root_path = Path::new(&root);
    let mut h = blake3::Hasher::new();
    h.update(b"slean lake cdn jobs 1\n");
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    // The toolchain's place too: a table holds its absolute paths (its `lib/lean`).
    let exe = exe.canonicalize().unwrap_or(exe);
    h.update(exe.as_os_str().as_encoded_bytes());
    let md = std::fs::metadata(&exe).map_err(|e| e.to_string())?;
    h.update(&md.len().to_le_bytes());
    if let Ok(m) = md.modified()
        && let Ok(d) = m.duration_since(std::time::UNIX_EPOCH)
    {
        h.update(&d.as_nanos().to_le_bytes());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        h.update(&md.ino().to_le_bytes());
    }
    h.update(std::env::consts::OS.as_bytes());
    h.update(std::env::consts::ARCH.as_bytes());
    let manifest: serde_json::Value = std::fs::read_to_string(root_path.join("lake-manifest.json"))
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .ok_or("no manifest")?;
    let entries = manifest["packages"].as_array().cloned().unwrap_or_default();
    let ws_root = crate::config::workspace::root(ws);
    let installing = crate::cdn::installing();
    let mut checks = Vec::new();
    let mut deps = 0;
    for pkg in crate::config::workspace::packages(ws).iter() {
        let name = slean_init::core_data::init::data::to_string::name::name_to_string(
            crate::config::package::name(pkg),
            false,
        )
        .as_str()
        .to_string();
        let dir = crate::config::package::root_dir(pkg.clone())
            .to_string()
            .as_str()
            .to_string();
        let rel = Path::new(&dir)
            .strip_prefix(root_path)
            .map(|p| p.display().to_string())
            .unwrap_or_else(|_| dir.clone());
        h.update(format!("\0package {name} {rel}\0").as_bytes());
        if pkg.ptr_eq(&ws_root) {
            continue;
        }
        deps += 1;
        let entry = entries
            .iter()
            .find(|e| e["name"].as_str() == Some(name.as_str()))
            .ok_or_else(|| format!("{name} is not in the manifest"))?;
        h.update(entry.to_string().as_bytes());
        let lib = PathBuf::from(
            crate::config::package::lean_lib_dir(pkg.clone())
                .to_string()
                .as_str(),
        );
        // The package pack the install running behind the build puts in place (its build
        // directory made empty for it), else the one in place, which its library directory holds
        // alone (nothing built there since).
        let id: String = match installing
            .as_ref()
            .filter(|(names, _)| names.contains(&name))
        {
            Some((_, id)) => id.clone(),
            None => {
                let pack = lib.join(slean_pack::cdn::install::PACK_FILE);
                let mut head = [0u8; 64];
                {
                    use std::io::Read as _;
                    std::fs::File::open(&pack)
                        .and_then(|mut f| f.read_exact(&mut head))
                        .map_err(|_| format!("{name} has no CDN package pack"))?;
                }
                let others = std::fs::read_dir(&lib)
                    .map_err(|e| format!("{}: {e}", lib.display()))?
                    .filter_map(|e| e.ok())
                    .filter(|e| e.file_name() != slean_pack::cdn::install::PACK_FILE)
                    .count();
                if others != 0 {
                    return Err(format!(
                        "{name}'s library directory holds files of a local build"
                    ));
                }
                head[48..64].iter().map(|b| format!("{b:02x}")).collect()
            }
        };
        h.update(id.as_bytes());
        let rev = entry["rev"].as_str().unwrap_or_default().to_string();
        checks.push((PathBuf::from(&dir), rev));
    }
    if deps == 0 {
        return Err("no dependency".into());
    }
    // The checkouts, at once.
    let results: Vec<Result<(), String>> = slean_base::sync::scope(|s| {
        let hs: Vec<_> = checks
            .iter()
            .map(|(dir, rev)| s.spawn(move || clean_at(dir, rev)))
            .collect();
        hs.into_iter()
            .map(|t| t.join().unwrap_or_else(|_| Err("git panicked".into())))
            .collect()
    });
    for r in results {
        r?;
    }
    // Each package's Lake configuration trace (its requirer's options, its file's hash).
    let config = root_path.join(".lake").join("config");
    let mut traces: Vec<(String, String)> = Vec::new();
    if let Ok(dirs) = std::fs::read_dir(&config) {
        for d in dirs.flatten() {
            let t = d.path().join("lakefile.olean.trace");
            if let Ok(text) = std::fs::read_to_string(&t) {
                traces.push((d.file_name().to_string_lossy().into_owned(), text));
            }
        }
    }
    traces.sort();
    for (d, t) in &traces {
        h.update(format!("\0config {d}\0{t}").as_bytes());
    }
    let mut env: Vec<(String, String)> = std::env::vars().filter(|(k, _)| keyed_env(k)).collect();
    env.sort();
    for (k, v) in &env {
        h.update(format!("\0env {k}={v}").as_bytes());
    }
    let key: String = h.finalize().as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    Ok((key, root))
}

/// spec 031 FR123: as `lake build` starts (`ws` loaded, no plan of its own reused): the table of
/// `ws`'s key taken when slean's cache holds one, else this build's to record ([`keep`]).
pub fn take(ws: &Obj) {
    if super::jobs::active() || !super::jobs::recording() {
        return;
    }
    let t0 = std::time::Instant::now();
    let (key, root) = match key(ws) {
        Ok(k) => k,
        Err(why) => {
            log(&format!("no CDN jobs: {why}"));
            return;
        }
    };
    let Some(dir) = slean_base::cache_dir("lake-jobs") else {
        return;
    };
    let file = dir.join(format!("{key}.jobs"));
    match std::fs::read(&file) {
        Ok(bytes) => {
            if super::jobs::install_cdn(&bytes, &root) {
                super::jobs::verify(ws);
                *PENDING.lock().unwrap_or_else(|e| e.into_inner()) =
                    Some((file, root, super::jobs::reusing_cdn()));
                log(&format!(
                    "CDN jobs {key} {} ({} ms)",
                    if super::jobs::reusing_cdn() {
                        "taken"
                    } else {
                        "not taken"
                    },
                    t0.elapsed().as_millis()
                ));
            }
        }
        Err(_) => {
            *PENDING.lock().unwrap_or_else(|e| e.into_inner()) = Some((file, root, false));
            log(&format!(
                "CDN jobs {key}: none yet, this build's kept ({} ms)",
                t0.elapsed().as_millis()
            ));
        }
    }
}

/// spec 031 FR123: as a build ends well (`code` 0) that found no table for its key, or took one
/// that lacked a boundary key it fetched: its jobs outside the root package kept as that key's
/// table, written aside and renamed into place.
pub(super) fn keep(code: i32) {
    let Some((file, root, took)) = PENDING.lock().unwrap_or_else(|e| e.into_inner()).take() else {
        return;
    };
    if code != 0 || (took && !super::jobs::cdn_missed()) {
        return;
    }
    let t0 = std::time::Instant::now();
    match super::jobs::capture_cdn(&root) {
        Ok(bytes) => {
            let tmp = file.with_extension(format!("jobs.{}", std::process::id()));
            let written = file
                .parent()
                .map_or(Ok(()), std::fs::create_dir_all)
                .and_then(|_| std::fs::write(&tmp, &bytes))
                .and_then(|_| std::fs::rename(&tmp, &file));
            if written.is_err() {
                let _ = std::fs::remove_file(&tmp);
            }
            log(&format!(
                "CDN jobs kept: {} bytes ({} ms){}",
                bytes.len(),
                t0.elapsed().as_millis(),
                written
                    .err()
                    .map(|e| format!(", not written: {e}"))
                    .unwrap_or_default()
            ));
        }
        Err(why) => log(&format!("CDN jobs not kept: {why}")),
    }
}
