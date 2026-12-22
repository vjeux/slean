//! `cargo xtask proof-check` (spec 003 FR24): verifies every Lean 4 formal proof under `proofs/`
//! using `slean` itself (`target/slean-toolchain/bin/lean`), enforcing zero `sorry`/`admit`/custom
//! `axiom` declarations and verifying every `#print axioms` line uses only standard Lean axioms
//! (`propext`, `Classical.choice`, `Quot.sound`).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

pub const USAGE: &str = "  proof-check [--lean BIN] [FILE...]
      spec 003 FR24: verify proofs/*.lean (or the given files) with BIN (default
      target/slean-toolchain/bin/lean): zero sorry/admit/custom axioms in source, zero errors or
      warnings, and every #print axioms line uses only propext, Classical.choice, and Quot.sound.
";

const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Strip Lean `-- ...` line comments and nested `/- ... -/` block comments (as well as string
/// literals `"..."`) so source-level keyword checks inspect only live Lean code.
fn strip_lean_comments_and_strings(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let mut block_depth: usize = 0;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            out.push(' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Static source check (spec 003 FR24): refuses any live `sorry`, `admit`, or `axiom` declaration
/// outside comments and strings.
pub fn check_source_clean(text: &str) -> Result<(), String> {
    let stripped = strip_lean_comments_and_strings(text);
    for (idx, line) in stripped.lines().enumerate() {
        let lineno = idx + 1;
        let mut prev_tok = "";
        for tok in line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '#')) {
            if tok.is_empty() {
                continue;
            }
            if tok == "sorry" || tok == "admit" {
                return Err(format!("line {lineno}: forbidden `{tok}` in proof source"));
            }
            // Reject top-level `axiom <name>` declarations (while allowing `#print axioms`).
            if tok == "axiom" && prev_tok != "#print" {
                return Err(format!(
                    "line {lineno}: forbidden custom `axiom` declaration in proof source"
                ));
            }
            prev_tok = tok;
        }
    }
    Ok(())
}

/// Validates stdout from running Lean on a proof file with `#print axioms` checks:
/// - refuses any `error:` or `warning:` lines;
/// - requires at least one `'...' depends on axioms: [...]` report (including Lean's multi-line
///   wrapped lists);
/// - refuses `sorryAx` or any axiom outside [`ALLOWED_AXIOMS`].
pub fn check_axioms_output(out: &str) -> Result<usize, String> {
    let mut checked = 0usize;
    let mut lines = out.lines();
    while let Some(line) = lines.next() {
        if line.contains(": error") {
            return Err(format!("Lean error: {line}"));
        }
        if line.contains(": warning") {
            return Err(format!("Lean warning: {line}"));
        }
        if let Some((_, rest)) = line.split_once("depends on axioms:") {
            checked += 1;
            let mut list = rest.trim().to_string();
            while !list.ends_with(']') {
                let Some(next) = lines.next() else {
                    return Err(format!("unterminated axiom list: {line}"));
                };
                if next.contains(": error") {
                    return Err(format!("Lean error: {next}"));
                }
                if next.contains(": warning") {
                    return Err(format!("Lean warning: {next}"));
                }
                list.push(' ');
                list.push_str(next.trim());
            }
            let inner = list
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed axiom list: {line}"))?;
            for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                if !ALLOWED_AXIOMS.contains(&ax) {
                    return Err(format!("non-standard axiom `{ax}` in: {line}"));
                }
            }
        } else if line.contains("does not depend on any axioms") {
            checked += 1;
        }
    }
    if checked == 0 {
        return Err(
            "no `#print axioms` output found: add `#print axioms` for every main theorem".into(),
        );
    }
    Ok(checked)
}

/// Sorted list of all `proofs/*.lean` files under `root`.
pub fn proof_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let dir = root.join("proofs");
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_file() && path.extension().is_some_and(|e| e == "lean") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

/// Verify one proof file: static source check + execution under `lean` + axiom audit.
fn check_one(lean: &Path, file: &Path) -> Result<(usize, f64), String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    check_source_clean(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    let t0 = Instant::now();
    let out = Command::new(lean)
        .arg(file)
        .output()
        .map_err(|e| format!("running {}: {e}", lean.display()))?;
    let secs = t0.elapsed().as_secs_f64();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "{} failed ({}):\n{}{}",
            file.display(),
            out.status,
            stdout,
            stderr
        ));
    }
    let count = check_axioms_output(&stdout).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok((count, secs))
}

pub fn run_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let mut lean = root.join("target/slean-toolchain/bin/lean");
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--lean" => lean = PathBuf::from(args.next().ok_or("--lean: a path")?),
            other if other.starts_with('-') => {
                return Err(format!("proof-check: unknown argument {other}\n{USAGE}"));
            }
            other => files.push(PathBuf::from(other)),
        }
    }
    if files.is_empty() {
        files = proof_files(&root)?;
    }
    if files.is_empty() {
        return Err("proof-check: no .lean files found under proofs/".into());
    }
    if !lean.is_file() {
        return Err(format!(
            "proof-check: {} is missing: run `cargo xtask slean` first (or pass --lean BIN)",
            lean.display()
        ));
    }
    for file in &files {
        let (axioms, secs) = check_one(&lean, file)?;
        eprintln!(
            "proof-check: ok ({axioms} #print axioms verified, {secs:.2}s)  {}",
            file.display()
        );
    }
    Ok(())
}

/// pre-push hook (spec 003 FR24): when commits touch `proofs/`, always run the static source check
/// and also run `slean` over every proof file whenever `target/slean-toolchain/bin/lean` exists. What did
/// not run and why, when it doesn't.
pub fn pre_push(root: &Path, changed: &[&str]) -> Result<Option<String>, String> {
    if !changed.iter().any(|f| f.starts_with("proofs/")) {
        return Ok(None);
    }
    let files = proof_files(root)?;
    for file in &files {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        check_source_clean(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    let lean = root.join("target/slean-toolchain/bin/lean");
    if !lean.is_file() {
        return Ok(Some(format!(
            "proof-check, but for its scan of the {} sources: there is no {} (`cargo xtask slean`, then `cargo xtask proof-check`)",
            files.len(),
            lean.display()
        )));
    }
    eprintln!("pre-push: proof-check (spec 003 FR24)");
    for file in &files {
        let (axioms, secs) = check_one(&lean, file)?;
        eprintln!(
            "pre-push: proof-check ok ({axioms} #print axioms verified, {secs:.2}s)  {}",
            file.display()
        );
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR24: static proof scan accepts clean Lean 4 proofs (even with comments mentioning
    /// `sorry`) and rejects live `sorry`, `admit`, and custom `axiom` declarations.
    #[test]
    fn source_check_rejects_sorry_and_custom_axioms() {
        let clean = "/- zero sorry, zero axiom -/\n-- no sorry here\ntheorem ok : 1 + 1 = 2 := rfl\n#print axioms ok\n";
        assert!(check_source_clean(clean).is_ok());

        let with_sorry = "theorem bad : False := by sorry\n";
        assert!(check_source_clean(with_sorry).is_err());

        let with_admit = "theorem bad : False := by admit\n";
        assert!(check_source_clean(with_admit).is_err());

        let with_axiom = "axiom bogus : False\n";
        assert!(check_source_clean(with_axiom).is_err());
    }

    /// spec 003 FR24: axiom audit accepts only standard Lean axioms (`propext`, `Classical.choice`,
    /// `Quot.sound`) and rejects `sorryAx`, custom axioms, warnings, errors, and empty reports.
    #[test]
    fn axiom_check_accepts_standard_axioms_and_rejects_sorry_or_custom() {
        let ok = "'AllocProtocol.no_page_uaf' depends on axioms: [propext, Classical.choice, Quot.sound]\n\
                  'AllocPackedProtocol.bug_packed_without_claim_guard_cross_heap' depends on axioms: [propext,\n\
                   Classical.choice,\n\
                   Quot.sound]\n\
                  'AllocProtocol.blockAddr_aligned' depends on axioms: [propext]\n";
        assert_eq!(check_axioms_output(ok), Ok(3));

        let with_sorry = "'AllocProtocol.no_page_uaf' depends on axioms: [propext, sorryAx]\n";
        assert!(check_axioms_output(with_sorry).is_err());

        let with_custom = "'AllocProtocol.no_page_uaf' depends on axioms: [propext, MyAxiom]\n";
        assert!(check_axioms_output(with_custom).is_err());

        let with_warning = "proofs/AllocProtocol.lean:1:1: warning: declaration uses `sorry`\n\
                            'AllocProtocol.no_page_uaf' depends on axioms: [propext]\n";
        assert!(check_axioms_output(with_warning).is_err());

        assert!(check_axioms_output("").is_err());
    }
}
