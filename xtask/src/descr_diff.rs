//! `cargo xtask descr-diff`: every `ParserDescr`/`TrailingParserDescr` constant of the chosen
//! modules, evaluated (`Environment.evalConst`) under the reference toolchain and under the slean
//! toolchain, and the two printed descriptors compared. A closed term that slean exports under the
//! right name with another version's value (abi-verify sees only names) shows up here.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  descr-diff [--reference <toolchain>] [<module prefix>...]
      Evaluate every ParserDescr/TrailingParserDescr constant with IR of the modules under the
      given prefixes (default: Init Std Lean) with the reference toolchain's `lean --run` and with
      target/slean-toolchain/bin/lean, and list the constants whose descriptors differ or that only
      one side has. --reference defaults to $LEAN_SYSROOT. Fails when any differ.
";

/// The dump both toolchains run: one `<name>\t<descriptor>` line per constant, sorted by name.
const SCRIPT: &str = include_str!("descr_dump.lean");

/// `cargo xtask descr-diff`.
pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut reference = None;
    let mut prefixes = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--reference" => {
                let dir = args
                    .next()
                    .ok_or("--reference needs a toolchain directory")?;
                reference = Some(PathBuf::from(dir));
            }
            _ => prefixes.push(a),
        }
    }
    if prefixes.is_empty() {
        prefixes = ["Init", "Std", "Lean"].map(String::from).to_vec();
    }
    let reference = match reference {
        Some(dir) => dir,
        None => PathBuf::from(
            std::env::var("LEAN_SYSROOT").map_err(|_| "pass --reference or set LEAN_SYSROOT")?,
        ),
    };
    let reference = reference
        .canonicalize()
        .map_err(|e| format!("{}: {e}", reference.display()))?;
    let slean = Path::new("target/slean-toolchain");
    if !slean.join("bin").join("lean").exists() {
        return Err(
            "target/slean-toolchain/bin/lean is missing: run `cargo xtask slean` first".into(),
        );
    }
    let slean = slean.canonicalize().map_err(|e| e.to_string())?;
    let dir = std::env::temp_dir().join(format!("slean-descr-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    std::fs::write(dir.join("DescrDump.lean"), SCRIPT).map_err(|e| e.to_string())?;
    let lib = reference.join("lib").join("lean");
    let dumps = dump(&reference, &lib, &dir, &prefixes, false)
        .and_then(|r| Ok((r, dump(&slean, &lib, &dir, &prefixes, true)?)));
    let _ = std::fs::remove_dir_all(&dir);
    let (reference, slean) = dumps?;
    compare(&reference, &slean)
}

/// The descriptors `toolchain`'s `lean --run` prints, by constant name. The stock `--run` starts
/// `lean` itself, so the toolchain's `bin` goes first on `PATH`; both read the reference's
/// `.olean` files.
fn dump(
    toolchain: &Path,
    lib: &Path,
    dir: &Path,
    prefixes: &[String],
    slean: bool,
) -> Result<BTreeMap<String, String>, String> {
    let bin = toolchain.join("bin");
    let path = std::env::join_paths(std::iter::once(bin.clone()).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .map_err(|e| e.to_string())?;
    let mut cmd = Command::new(bin.join("lean"));
    cmd.arg("--run")
        .arg("DescrDump.lean")
        .args(prefixes)
        .current_dir(dir)
        .env("PATH", path)
        .env("LEAN_PATH", lib);
    if slean {
        // spec 040 FR54: the oracle's parity defaults (proof cache and CDN off).
        cmd.envs(slean_oracle::slean::PARITY_DEFAULTS.iter().copied());
    }
    let out = cmd
        .output()
        .map_err(|e| format!("{}: {e}", bin.join("lean").display()))?;
    if !out.status.success() {
        return Err(format!(
            "{} --run DescrDump.lean failed ({}):\n{}{}",
            bin.join("lean").display(),
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| l.split_once('\t'))
        .map(|(name, descr)| (name.to_string(), descr.to_string()))
        .collect())
}

/// Prints each constant whose descriptors differ (from their first differing character) or that
/// one side lacks; fails when there is any.
fn compare(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
) -> Result<(), String> {
    let mut bad = 0usize;
    for (name, r) in reference {
        match slean.get(name) {
            Some(s) if s == r => {}
            Some(s) => {
                bad += 1;
                let at = r
                    .char_indices()
                    .zip(s.chars())
                    .find(|((_, a), b)| a != b)
                    .map_or(r.len().min(s.len()), |((i, _), _)| i);
                let from = r[..at].char_indices().rev().nth(40).map_or(0, |(i, _)| i);
                let tail = |d: &str| d[from..].chars().take(200).collect::<String>();
                println!(
                    "differs: {name}\n  reference: …{}\n  slean:     …{}",
                    tail(r),
                    tail(s)
                );
            }
            None => {
                bad += 1;
                println!("only in the reference: {name}");
            }
        }
    }
    for name in slean.keys().filter(|n| !reference.contains_key(*n)) {
        bad += 1;
        println!("only in slean: {name}");
    }
    println!("{} constants, {bad} differ", reference.len());
    if bad == 0 {
        Ok(())
    } else {
        Err(format!("{bad} parser descriptors differ"))
    }
}

#[cfg(test)]
mod tests {
    use super::compare;
    use std::collections::BTreeMap;

    fn map(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
        entries
            .iter()
            .map(|(n, d)| (n.to_string(), d.to_string()))
            .collect()
    }

    #[test]
    fn equal_descriptors_pass() {
        let a = map(&[("A.p", "(node A.p 1024 (symbol \"p\"))")]);
        assert!(compare(&a, &a.clone()).is_ok());
    }

    #[test]
    fn a_changed_or_missing_descriptor_fails() {
        let reference = map(&[
            ("A.p", "(node A.p 1024 (symbol \"p\"))"),
            ("A.q", "(cat term 0)"),
        ]);
        let changed = map(&[
            ("A.p", "(node A.p 1022 (symbol \"p\"))"),
            ("A.q", "(cat term 0)"),
        ]);
        assert!(compare(&reference, &changed).is_err());
        let missing = map(&[("A.p", "(node A.p 1024 (symbol \"p\"))")]);
        assert!(compare(&reference, &missing).is_err());
        let extra = map(&[
            ("A.p", "(node A.p 1024 (symbol \"p\"))"),
            ("A.q", "(cat term 0)"),
            ("A.r", "(cat term 0)"),
        ]);
        assert!(compare(&reference, &extra).is_err());
    }
}
