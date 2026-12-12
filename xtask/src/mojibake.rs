//! `cargo xtask mojibake [--fix] PATH...`: finds UTF-8 text that was decoded as Latin-1 and
//! encoded again (`←` as `â\u{86}\u{90}`, `×` as `Ã\u{97}`, `⟨` as `â\u{9f}¨`), which edits made
//! through a Latin-1 pipe leave in comments, and with `--fix` repairs it. A run of characters in
//! U+0080..U+00FF whose bytes form one UTF-8 character is that character; each file and line
//! found is listed. Directories are walked for `.rs`, `.lean`, `.md` and `.txt` files.

use std::path::{Path, PathBuf};

pub const USAGE: &str = "  mojibake [--fix] PATH...
      UTF-8 text decoded as Latin-1 and encoded again (`←` as `â` + two control characters):
      lists each file and line; --fix rewrites them with the characters they were.
";

/// The UTF-8 sequence length a Latin-1 character starts, read as a byte: 2 to 4 for a lead
/// byte, `None` otherwise (ASCII, a continuation byte, or an invalid lead).
fn lead_len(c: char) -> Option<usize> {
    match c as u32 {
        0xC2..=0xDF => Some(2),
        0xE0..=0xEF => Some(3),
        0xF0..=0xF4 => Some(4),
        _ => None,
    }
}

/// `s` with its double-encoded characters repaired, or `None` when it has none.
pub fn repair(s: &str) -> Option<String> {
    let cs: Vec<char> = s.chars().collect();
    let mut out = String::with_capacity(s.len());
    let mut changed = false;
    let mut i = 0;
    while i < cs.len() {
        if let Some(n) = lead_len(cs[i])
            && i + n <= cs.len()
            && cs[i + 1..i + n]
                .iter()
                .all(|&c| (0x80..=0xBF).contains(&(c as u32)))
        {
            let bytes: Vec<u8> = cs[i..i + n].iter().map(|&c| c as u32 as u8).collect();
            if let Ok(t) = std::str::from_utf8(&bytes) {
                out.push_str(t);
                changed = true;
                i += n;
                continue;
            }
        }
        out.push(cs[i]);
        i += 1;
    }
    changed.then_some(out)
}

fn files(p: &Path, out: &mut Vec<PathBuf>) {
    if p.is_dir() {
        let Ok(rd) = std::fs::read_dir(p) else { return };
        let mut es: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        es.sort();
        for e in es {
            if e.file_name().is_some_and(|n| n == "target" || n == ".git") {
                continue;
            }
            files(&e, out);
        }
    } else if p
        .extension()
        .is_some_and(|x| x == "rs" || x == "lean" || x == "md" || x == "txt")
    {
        out.push(p.to_path_buf());
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut fix = false;
    let mut paths = Vec::new();
    for a in args {
        if a == "--fix" {
            fix = true;
        } else {
            paths.push(PathBuf::from(a));
        }
    }
    if paths.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let mut fs = Vec::new();
    for p in &paths {
        files(p, &mut fs);
    }
    let mut found = 0;
    for f in fs {
        let Ok(text) = std::fs::read_to_string(&f) else {
            continue;
        };
        let Some(fixed) = repair(&text) else {
            continue;
        };
        for (n, (a, b)) in text.lines().zip(fixed.lines()).enumerate() {
            if a != b {
                found += 1;
                println!("{}:{}: {}", f.display(), n + 1, b.trim());
            }
        }
        if fix {
            std::fs::write(&f, fixed).map_err(|e| format!("{}: {e}", f.display()))?;
        }
    }
    println!(
        "mojibake: {found} line(s){}",
        if fix && found > 0 { " repaired" } else { "" }
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::repair;

    #[test]
    fn double_encoded_characters_are_repaired() {
        assert_eq!(
            repair("(\u{e2}\u{86}\u{90} getEnv) List A \u{c3}\u{97} B").as_deref(),
            Some("(← getEnv) List A × B")
        );
        assert_eq!(
            repair("`\u{e2}\u{9f}\u{a8}a, b\u{e2}\u{9f}\u{a9}` \u{e2}\u{89}\u{a5} n").as_deref(),
            Some("`⟨a, b⟩` ≥ n")
        );
    }

    #[test]
    fn real_text_is_left_alone() {
        assert_eq!(repair("plain ASCII, ← and × as they are, café"), None);
    }
}
