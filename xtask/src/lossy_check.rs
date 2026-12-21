//! spec 014 FR78 (spec 006 FR16, rule #1.2: no lossy casts at the Lean↔Rust boundary): the
//! trusted core reads no Lean number with a default for the numbers past a machine word.
//!
//! `n.to_u64().unwrap_or(0)` and `n.unbox().unwrap_or(0)` make two numbers one: they read
//! `x.«2^64»` as `x.0` (the correctness postmortem's F8), or a record's count past the scalar range
//! as 0 (F9). The trusted core's crates refuse such a number instead: an `unsupported` decoding, an
//! error, a `None` the caller answers. This check finds a number read (`to_u64`, `to_u32`,
//! `to_usize`, `to_i64`, `unbox`) followed by `unwrap_or` or `unwrap_or_default` in their sources,
//! a call chain split across lines included.

use std::path::Path;

/// The trusted core (AGENTS.md rule #1.2).
const TRUSTED: &[&str] = &[
    "engines/slean-kernel",
    "ports/slean-kernel-lean",
    "engines/slean-term",
    "engines/slean-pack",
    "ports/slean-meta-arena",
];

/// The reads of a number that can fail.
const READS: &[&str] = &["to_u64", "to_u32", "to_usize", "to_i64", "unbox"];

/// The defaults that swallow the failure.
const DEFAULTS: &[&str] = &["unwrap_or(", "unwrap_or_default("];

/// `cargo xtask lossy-check`.
pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let n = check(&crate::util::repo_root())?;
    eprintln!("lossy-check: {n} files of the trusted core, no number read with a default");
    Ok(())
}

/// The trusted core's Rust files read with a default, as errors (`file:line: …`); `Ok` with the
/// number of files read when there is none.
pub fn check(root: &Path) -> Result<usize, String> {
    let mut files = Vec::new();
    for dir in TRUSTED {
        crate::util::walk(&root.join(dir), &mut files);
    }
    files.retain(|f| {
        f.extension().is_some_and(|e| e == "rs")
            && !f.components().any(|c| c.as_os_str() == "target")
    });
    files.sort();
    let mut errors = Vec::new();
    for f in &files {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        let rel = f.strip_prefix(root).unwrap_or(f).display().to_string();
        for (line, read) in lossy_reads(&text) {
            errors.push(format!(
                "{rel}:{line}: a number read with `.{read}()` and a default: two numbers become one (spec 014 FR78); refuse the number instead"
            ));
        }
    }
    if errors.is_empty() {
        Ok(files.len())
    } else {
        Err(format!("lossy-check:\n{}", errors.join("\n")))
    }
}

/// The lines (1-based) of `text` where a number read is followed by a default, with the read.
fn lossy_reads(text: &str) -> Vec<(usize, &'static str)> {
    let mut out = Vec::new();
    for read in READS {
        let pat = format!(".{read}()");
        let mut from = 0;
        while let Some(i) = text[from..].find(&pat) {
            let at = from + i;
            from = at + pat.len();
            let rest = text[from..].trim_start();
            if let Some(rest) = rest.strip_prefix('.')
                && DEFAULTS.iter().any(|d| rest.trim_start().starts_with(d))
            {
                out.push((text[..at].matches('\n').count() + 1, *read));
            }
        }
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::lossy_reads;

    /// spec 014 FR78: a number read with a default is found, on one line or across lines; a read
    /// whose failure is handled is not.
    #[test]
    fn a_number_read_with_a_default_is_found() {
        let text = "let a = i.to_u64().unwrap_or(0);\nlet b = n\n    .to_u64()\n    .unwrap_or(0) as u32;\nlet c = o.as_obj().unbox().unwrap_or_default();\nlet d = i.to_u64()?;\nlet e = i.to_u64().unwrap_or_else(|| refuse());\nlet f = o.unbox().ok_or(E)?;\n";
        assert_eq!(
            lossy_reads(text),
            vec![(1, "to_u64"), (3, "to_u64"), (5, "unbox")]
        );
    }
}
