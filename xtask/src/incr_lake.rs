//! `cargo xtask incr-check --lake`: spec 043 FR17, Lake's cut-off across files (phase 3) against
//! a clean `lake build`. Each scenario file (tests/incr-lake) holds the files of a workspace, each
//! after a `-- incr-lake: <path>` line, then its edits, each after a
//! `-- incr-lake: edit <path> [cut=<module>,…] [rebuilt=<module>,…]` line with the file's new
//! text (and the other files the same edit writes, each after a `-- incr-lake: also <path>`
//! line). The workspace is built, then each edit is made and the workspace built again: the modules
//! `cut=` lists must have kept their outputs without being elaborated (the cut-off), those
//! `rebuilt=` lists must have been elaborated again, and every output of the build (each module's
//! pack or `.olean` parts, `.ilean`, trace with its messages, setup) must be byte for byte a clean
//! build's of the same files in the same directory.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// One edit of a scenario: the file, its new text, the other files it writes too (`also`
/// lines), and the modules it must cut off and rebuild.
pub struct Step {
    pub file: String,
    pub text: String,
    pub also: Vec<(String, String)>,
    pub cut: Vec<String>,
    pub rebuilt: Vec<String>,
    /// The modules the edit's build must restore from Lake's artifact cache (spec 043 FR18).
    pub restored: Vec<String>,
}

/// A scenario's files (path, text) and its edits.
pub fn parse(text: &str) -> Result<(Vec<(String, String)>, Vec<Step>), String> {
    let mut files: Vec<(String, String)> = Vec::new();
    let mut steps: Vec<Step> = Vec::new();
    for line in text.split_inclusive('\n') {
        if let Some(rest) = line.trim_end().strip_prefix("-- incr-lake: ") {
            let mut words = rest.split_whitespace();
            match words.next() {
                // [`scenario`]'s option: the edits' builds keep a proof cache.
                Some("proof-cache") if files.is_empty() => {}
                Some("edit") => {
                    let file = words.next().ok_or("an edit names its file")?.to_string();
                    let (mut cut, mut rebuilt, mut restored) = (Vec::new(), Vec::new(), Vec::new());
                    for w in words {
                        if let Some(v) = w.strip_prefix("cut=") {
                            cut.extend(v.split(',').map(String::from));
                        } else if let Some(v) = w.strip_prefix("rebuilt=") {
                            rebuilt.extend(v.split(',').map(String::from));
                        } else if let Some(v) = w.strip_prefix("restored=") {
                            restored.extend(v.split(',').map(String::from));
                        } else {
                            return Err(format!(
                                "an edit's word is `cut=`, `rebuilt=` or `restored=`, not `{w}`"
                            ));
                        }
                    }
                    steps.push(Step {
                        file,
                        text: String::new(),
                        also: Vec::new(),
                        cut,
                        rebuilt,
                        restored,
                    });
                }
                Some("also") => {
                    let file = words.next().ok_or("an `also` names its file")?.to_string();
                    let s = steps.last_mut().ok_or("an `also` follows an edit")?;
                    s.also.push((file, String::new()));
                }
                Some(path) if words.next().is_none() => {
                    if !steps.is_empty() {
                        return Err("the files come before the edits".into());
                    }
                    files.push((path.to_string(), String::new()));
                }
                _ => {
                    return Err(format!(
                        "a marker is `-- incr-lake: <file>` or `-- incr-lake: edit <file> …`, not `{}`",
                        line.trim_end()
                    ));
                }
            }
        } else if let Some(s) = steps.last_mut() {
            match s.also.last_mut() {
                Some((_, t)) => t.push_str(line),
                None => s.text.push_str(line),
            }
        } else if let Some(f) = files.last_mut() {
            f.1.push_str(line);
        } else if !line.trim().is_empty() && !line.starts_with("--") {
            return Err("text before the first `-- incr-lake: <file>` line".into());
        }
    }
    if files.is_empty() || steps.is_empty() {
        return Err("a scenario has files and edits".into());
    }
    Ok((files, steps))
}

/// `lake build` in `ws` with the cache home `cache`, its `SLEAN_LOG=incr` diagnostics appended to
/// `log`: its output, `Err` with it when the build fails.
fn lake(
    lake: &Path,
    ws: &Path,
    cache: &Path,
    log: &Path,
    off: bool,
    proofs: Option<&Path>,
    oleans: bool,
) -> Result<String, String> {
    let mut cmd = Command::new(lake);
    cmd.current_dir(ws).arg("build");
    // A proof cache's scenario writes `.olean` files, not packs: a pack ships the entries its
    // build stored (spec 017 FR48's second tier), which a clean build without the cache has not.
    if oleans {
        cmd.env("SLEAN_PACK", "0");
    }
    cmd.env("XDG_CACHE_HOME", cache);
    cmd.env("SLEAN_LOG", format!("incr={}", log.display()));
    // spec 017 FR48: a scenario's edits' builds keep the proofs they elaborate (every one, however
    // fast) when it asks (`-- incr-lake: proof-cache`): a hit must give the proof a clean build
    // elaborates. The clean builds elaborate every proof.
    match proofs {
        Some(dir) => {
            cmd.env("SLEAN_PROOF_CACHE", dir);
            cmd.env("SLEAN_TUNE", "proof-cache-min-ms=0");
        }
        None => {
            cmd.env("SLEAN_PROOF_CACHE", "0");
        }
    }
    if off {
        cmd.env("SLEAN_OFF", "xfile-cutoff");
    } else {
        cmd.env_remove("SLEAN_OFF");
    }
    let out = cmd
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    if out.status.success() {
        Ok(text)
    } else {
        Err(text)
    }
}

/// The module of a source path the log names (`…/ws/Ws/B.lean` is `Ws.B`).
fn module_of(ws: &Path, src: &str) -> Option<String> {
    let p = Path::new(src);
    let rel = p
        .strip_prefix(ws)
        .ok()
        .or_else(|| p.strip_prefix(std::fs::canonicalize(ws).ok()?).ok())?;
    let s = rel.with_extension("").to_string_lossy().replace('/', ".");
    Some(s)
}

/// The modules the log says were cut off, and those elaborated again.
fn decisions(ws: &Path, log: &str) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>) {
    let (mut cut, mut again, mut restored) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for line in log.lines() {
        let Some(rest) = line.strip_prefix("slean incr: ") else {
            continue;
        };
        let Some((src, what)) = rest.split_once(".lean: ") else {
            continue;
        };
        let Some(m) = module_of(ws, &format!("{src}.lean")) else {
            continue;
        };
        if what.starts_with("cut off") {
            cut.insert(m);
        } else if what.starts_with("rebuilt") || what.starts_with("elaborated again") {
            again.insert(m);
        } else if what.starts_with("restored from the cache") {
            restored.insert(m);
        }
    }
    (cut, again, restored)
}

/// Every output under `ws/.lake/build` (its `lib` and `ir`), each pack cut at its payload's end
/// with its records kept apart (their bytes, not their modification times), by path.
fn outputs(ws: &Path) -> Result<BTreeMap<String, Vec<u8>>, String> {
    let mut out = BTreeMap::new();
    let build = ws.join(".lake/build");
    let mut stack = vec![build.join("lib"), build.join("ir")];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            let rel = p
                .strip_prefix(&build)
                .map_err(|e| e.to_string())?
                .to_string_lossy()
                .into_owned();
            // The registry of the regions a build directory's runs mapped: no module's output.
            if rel.ends_with(".slean-regions") {
                continue;
            }
            let mut bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            // A setup names an import's artifacts in the build's artifact cache, each build here
            // its own (`cache`, `clean-cache`): the same files by their hashes.
            if rel.ends_with(".setup.json")
                && let Some(dir) = ws.parent()
            {
                let text = String::from_utf8_lossy(&bytes)
                    .replace(&format!("{}/clean-cache/", dir.display()), "<cache>/")
                    .replace(&format!("{}/cache/", dir.display()), "<cache>/");
                bytes = text.into_bytes();
            }
            if rel.ends_with(".slean") {
                out.insert(rel.clone(), payload(&bytes));
                for (k, r) in slean_pack::lake_traces::read_pack(&p).unwrap_or_default() {
                    out.insert(format!("{rel}#{k}"), r.data);
                }
            } else {
                out.insert(rel, bytes);
            }
        }
    }
    Ok(out)
}

/// A pack's bytes without its Lake records (spec 017 FR60): cut at its payload's end, the records
/// section's directory entry (its size and digest, which the records' modification times move)
/// cleared.
fn payload(bytes: &[u8]) -> Vec<u8> {
    use slean_pack::format::{DIR_ENTRY_LEN, HEADER_LEN, SectionKind};
    let end = slean_pack::lake_traces::module_payload_end(bytes);
    let mut out = bytes[..end].to_vec();
    if out.len() >= HEADER_LEN {
        let n = u32::from_le_bytes(out[84..88].try_into().expect("4 bytes")) as usize;
        for i in 0..n {
            let at = HEADER_LEN + i * DIR_ENTRY_LEN;
            if at + DIR_ENTRY_LEN > out.len() {
                break;
            }
            let kind = u16::from_le_bytes([out[at], out[at + 1]]);
            if kind == SectionKind::LakeTraces as u16 {
                out[at + 2..at + DIR_ENTRY_LEN].fill(0);
            }
        }
    }
    out
}

/// The workspace's lakefile: one library of every module under `Ws`.
const LAKEFILE: &str =
    "name = \"ws\"\ndefaultTargets = [\"Ws\"]\n\n[[lean_lib]]\nname = \"Ws\"\nglobs = [\"Ws.+\"]\n";

/// Runs the scenario `text` in `dir`: the number of edits checked.
pub fn scenario(lake_bin: &Path, dir: &Path, text: &str) -> Result<usize, String> {
    let (files, steps) = parse(text)?;
    let _ = std::fs::remove_dir_all(dir);
    let ws = dir.join("ws");
    std::fs::create_dir_all(&ws).map_err(|e| e.to_string())?;
    let ws = std::fs::canonicalize(&ws).map_err(|e| e.to_string())?;
    let write = |path: &str, text: &str| -> Result<(), String> {
        let p = ws.join(path);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))
    };
    write("lakefile.toml", LAKEFILE)?;
    for (path, text) in &files {
        write(path, text)?;
    }
    let cache = dir.join("cache");
    let log = dir.join("incr.log");
    let proofs = text
        .lines()
        .any(|l| l.trim_end() == "-- incr-lake: proof-cache")
        .then(|| dir.join("proofs"));
    let oleans = proofs.is_some();
    lake(
        lake_bin,
        &ws,
        &cache,
        &log,
        false,
        proofs.as_deref(),
        oleans,
    )
    .map_err(|e| format!("the first build failed:\n{e}"))?;
    for (i, step) in steps.iter().enumerate() {
        let at = format!("edit {} ({})", i + 1, step.file);
        write(&step.file, &step.text)?;
        for (path, text) in &step.also {
            write(path, text)?;
        }
        let _ = std::fs::remove_file(&log);
        let built = lake(
            lake_bin,
            &ws,
            &cache,
            &log,
            false,
            proofs.as_deref(),
            oleans,
        );
        let logged = std::fs::read_to_string(&log).unwrap_or_default();
        let (cut, again, restored) = decisions(&ws, &logged);
        // The clean build of the same files, in the same directory, with a cache of its own.
        let kept = ws.join(".lake-incr");
        let _ = std::fs::remove_dir_all(&kept);
        std::fs::rename(ws.join(".lake"), &kept).map_err(|e| e.to_string())?;
        let clean_cache = dir.join("clean-cache");
        let _ = std::fs::remove_dir_all(&clean_cache);
        let clean = lake(
            lake_bin,
            &ws,
            &clean_cache,
            &dir.join("clean.log"),
            false,
            None,
            oleans,
        );
        let clean_outs = outputs(&ws)?;
        let _ = std::fs::remove_dir_all(ws.join(".lake"));
        std::fs::rename(&kept, ws.join(".lake")).map_err(|e| e.to_string())?;
        match (&built, &clean) {
            (Ok(_), Ok(_)) => {}
            (Err(e), Ok(_)) => {
                return Err(format!("{at}: the build failed, a clean one did not:\n{e}"));
            }
            (Ok(_), Err(e)) => {
                return Err(format!(
                    "{at}: a clean build failed, this one did not:\n{e}"
                ));
            }
            (Err(e), Err(_)) => return Err(format!("{at}: the build failed:\n{e}")),
        }
        let outs = outputs(&ws)?;
        // A module Lake's artifact cache restored has the trace the cache writes (`synthetic`, its
        // artifacts named by their hashes), not a build's: its other outputs are compared.
        let restored_traces: Vec<String> = restored
            .iter()
            .map(|m| format!("{}.trace", m.replace('.', "/")))
            .collect();
        let differ: Vec<&String> = outs
            .keys()
            .chain(clean_outs.keys())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter(|k| outs.get(*k) != clean_outs.get(*k))
            .filter(|k| !restored_traces.iter().any(|t| k.ends_with(t.as_str())))
            .collect();
        if !differ.is_empty() {
            let show: Vec<String> = differ.iter().take(8).map(|k| k.to_string()).collect();
            // A trace's or a setup's two texts, for the reader (both are JSON).
            let texts: Vec<String> = differ
                .iter()
                .filter(|k| k.ends_with(".trace") || k.ends_with(".setup.json"))
                .take(3)
                .map(|k| {
                    let text = |m: &BTreeMap<String, Vec<u8>>| {
                        m.get(*k)
                            .map(|b| String::from_utf8_lossy(b).into_owned())
                            .unwrap_or_default()
                    };
                    format!(
                        "{k}:\n  this build:  {}\n  clean build: {}",
                        text(&outs),
                        text(&clean_outs)
                    )
                })
                .collect();
            return Err(format!(
                "{at}: {} outputs differ from a clean build's: {}\n{}\n{logged}",
                differ.len(),
                show.join(", "),
                texts.join("\n")
            ));
        }
        for m in &step.cut {
            if !cut.contains(m) {
                return Err(format!(
                    "{at}: {m} was not cut off (cut off: {cut:?}, elaborated: {again:?})\n{logged}"
                ));
            }
        }
        for m in &step.rebuilt {
            if cut.contains(m) {
                return Err(format!("{at}: {m} was cut off\n{logged}"));
            }
        }
        for m in &step.restored {
            if !restored.contains(m) {
                return Err(format!(
                    "{at}: {m} was not restored from the cache (restored: {restored:?})\n{logged}"
                ));
            }
        }
        println!(
            "  {at}: cut off {}, elaborated {}",
            cut.iter().cloned().collect::<Vec<_>>().join(" "),
            again.iter().cloned().collect::<Vec<_>>().join(" ")
        );
    }
    Ok(steps.len())
}

/// `incr-check --lake`: every scenario of `inputs` (each `.lean` file of a directory).
pub fn run(lake_bin: &Path, inputs: &[PathBuf], keep: bool) -> Result<(), String> {
    let mut files = Vec::new();
    for i in inputs {
        if i.is_dir() {
            let mut fs: Vec<PathBuf> = std::fs::read_dir(i)
                .map_err(|e| format!("{}: {e}", i.display()))?
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "lean"))
                .collect();
            fs.sort();
            files.extend(fs);
        } else {
            files.push(i.clone());
        }
    }
    let scratch = std::env::temp_dir().join(format!("slean-incr-lake-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut failures = Vec::new();
    for f in &files {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        let name = f
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        println!("{name}:");
        match scenario(lake_bin, &scratch.join(&name), &text) {
            Ok(n) => println!("{name}: {n} edits, every output a clean build's"),
            Err(e) => {
                println!("{name}: FAILED: {e}");
                failures.push(name);
            }
        }
    }
    if !keep {
        let _ = std::fs::remove_dir_all(&scratch);
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{} scenario(s) failed: {}",
            failures.len(),
            failures.join(", ")
        ))
    }
}
