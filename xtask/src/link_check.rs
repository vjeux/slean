//! `cargo xtask link-check`: the all-Rust finish line (the coordinator's 8am goal, Dec 9). slean is
//! linked without Lean's compiled implementation (libLean.a and libLeanOriginals.a: every module
//! outside Init and Std), and the symbols left unresolved are listed by owner: what the Rust
//! port still needs from Lean's compiled code.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str = "  link-check
      Links slean without Lean's compiled implementation (libLean.a, libLeanOriginals.a: every
      module outside Init and Std) and lists the unresolved symbols by owner and module: what the
      Rust port still needs from Lean's compiled code. Needs a `cargo xtask slean` build; captures
      slean-cli's link command (`cargo rustc ... -- --print=link-args`) and relinks it with every
      undefined symbol reported.
";

/// The quoted arguments of a printed link command (`KEY="v" "cc" "-m64" ...`): the environment
/// assignments and the arguments.
pub fn parse_command(text: &str) -> (Vec<(String, String)>, Vec<String>) {
    let mut env = vec![];
    let mut args = vec![];
    let mut chars = text.chars().peekable();
    let mut key = String::new();
    while let Some(c) = chars.next() {
        match c {
            '"' => {
                let mut v = String::new();
                while let Some(c) = chars.next() {
                    match c {
                        '\\' => {
                            if let Some(n) = chars.next() {
                                v.push(n);
                            }
                        }
                        '"' => break,
                        _ => v.push(c),
                    }
                }
                if let Some(k) = key.strip_suffix('=') {
                    env.push((k.to_string(), v));
                } else {
                    args.push(v);
                }
                key.clear();
            }
            c if c.is_whitespace() => key.clear(),
            _ => key.push(c),
        }
    }
    (env, args)
}

/// The undefined symbols of an lld error output (`rust-lld: error: undefined symbol: X`).
pub fn undefined_symbols(stderr: &str) -> BTreeSet<String> {
    stderr
        .lines()
        .filter_map(|l| {
            l.split_once("undefined symbol: ")
                .map(|(_, s)| s.trim().to_string())
        })
        .collect()
}

/// The module of each symbol the objects of `rsp` files define (`obj/Lean/Elab/Term.o` →
/// `Lean.Elab.Term`; `orig/Lean.Elab.Term.o` → `Lean.Elab.Term`).
fn symbol_modules(rsps: &[PathBuf]) -> Result<BTreeMap<String, String>, String> {
    let mut objs: Vec<String> = vec![];
    for r in rsps {
        let text = std::fs::read_to_string(r).map_err(|e| format!("{}: {e}", r.display()))?;
        objs.extend(text.lines().map(|l| l.trim().trim_matches('"').to_string()));
    }
    let module_of = |o: &str| -> String {
        let p = Path::new(o);
        if let Some(i) = o.find("/obj/") {
            o[i + 5..].trim_end_matches(".o").replace('/', ".")
        } else {
            p.file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_default()
        }
    };
    let mut out = BTreeMap::new();
    for chunk in objs.chunks(200) {
        let o = Command::new("nm")
            .args(["-A", "--defined-only", "-g"])
            .args(chunk)
            .output()
            .map_err(|e| format!("nm: {e}"))?;
        for l in String::from_utf8_lossy(&o.stdout).lines() {
            // `path.o:0000000000000000 T symbol` (nm -A: no space after the colon)
            let Some((path, rest)) = l.split_once(':') else {
                continue;
            };
            if let Some(sym) = rest.split_whitespace().nth(2) {
                out.insert(sym.to_string(), module_of(path));
            }
        }
    }
    Ok(out)
}

pub fn run(_args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let lib = root.join("target/slean/lib");
    let link_args = root.join("target/slean/link-args.txt");
    if !link_args.exists() {
        return Err(
            "link-check needs a `cargo xtask slean` build (target/slean/link-args.txt)".into(),
        );
    }
    // slean-cli's link command, as `cargo xtask slean` links it.
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let o = Command::new(&cargo)
        .current_dir(&root)
        .args([
            "rustc",
            "--release",
            "-p",
            "slean-cli",
            "--bin",
            "slean",
            "--features",
            "slean-runtime",
            "--",
            "--print=link-args",
            // The codegen units' objects, which rustc deletes after its own link.
            "-C",
            "save-temps",
        ])
        .env("SLEAN_LINK_ARGS", &link_args)
        .output()
        .map_err(|e| format!("cargo rustc: {e}"))?;
    let printed = String::from_utf8_lossy(&o.stdout).to_string();
    let line = printed
        .lines()
        .find(|l| l.contains("\"-m64\"") || l.contains("\"cc\""))
        .ok_or("cargo rustc printed no link command")?;
    let (env, args) = parse_command(line);
    let (linker, rest) = args.split_first().ok_or("an empty link command")?;
    let out = std::env::temp_dir().join(format!("slean-link-check-{}", std::process::id()));
    let mut filtered: Vec<String> = vec![];
    let mut skip_next = false;
    for a in rest {
        if skip_next {
            skip_next = false;
            filtered.push(out.to_string_lossy().to_string());
            continue;
        }
        if a == "-o" {
            skip_next = true;
            filtered.push(a.clone());
            continue;
        }
        // Lean's compiled implementation goes; Init and Std stay.
        if a.ends_with("/libLean.a") || a.ends_with("/libLeanOriginals.a") {
            continue;
        }
        filtered.push(a.clone());
    }
    filtered.push("-Wl,--error-limit=0".into());
    let link = Command::new(linker)
        .args(&filtered)
        .envs(env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        .output()
        .map_err(|e| format!("{linker}: {e}"))?;
    let _ = std::fs::remove_file(&out);
    let stderr = String::from_utf8_lossy(&link.stderr).to_string();
    let undefined = undefined_symbols(&stderr);
    if !link.status.success() && undefined.is_empty() {
        return Err(format!(
            "link-check: the link failed without an undefined symbol:\n{}",
            stderr.lines().take(30).collect::<Vec<_>>().join("\n")
        ));
    }
    if link.status.success() && undefined.is_empty() {
        println!("link-check: slean links without Lean's compiled implementation");
        return Ok(());
    }
    let modules = symbol_modules(&[lib.join("libLean.rsp"), lib.join("libLeanOriginals.rsp")])?;
    // owner -> module -> symbols
    let mut by_owner: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut other = 0;
    for s in &undefined {
        match modules.get(s) {
            Some(m) => {
                *by_owner
                    .entry(crate::porting::owner(m).to_string())
                    .or_default()
                    .entry(m.clone())
                    .or_default() += 1
            }
            None => other += 1,
        }
    }
    let head = Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    println!(
        "link-check at {head}: {} unresolved symbols without Lean's compiled implementation ({other} not defined there either)\n\n| owner | symbols | modules | most |\n|---|--:|--:|---|",
        undefined.len()
    );
    let mut rows: Vec<(&String, &BTreeMap<String, usize>)> = by_owner.iter().collect();
    rows.sort_by_key(|(_, m)| std::cmp::Reverse(m.values().sum::<usize>()));
    for (owner, mods) in rows {
        let mut top: Vec<(&String, &usize)> = mods.iter().collect();
        top.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
        println!(
            "| {owner} | {} | {} | {} |",
            mods.values().sum::<usize>(),
            mods.len(),
            top.iter()
                .take(3)
                .map(|(m, n)| format!("{m} {n}"))
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    if other > 0 {
        let sample: Vec<&String> = undefined
            .iter()
            .filter(|s| !modules.contains_key(*s))
            .take(10)
            .collect();
        println!("\nnot defined by Lean's implementation either (first 10): {sample:?}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR27: the link command is parsed from rustc's printed form and lld's undefined
    /// symbols are read from its errors.
    #[test]
    fn link_commands_and_undefined_symbols_are_read() {
        let (env, args) = parse_command(
            r#"LC_ALL="C" PATH="/a:/b" "cc" "-m64" "/x/libLean.a" "-o" "/out" "a\"b""#,
        );
        assert_eq!(
            env,
            vec![
                ("LC_ALL".into(), "C".into()),
                ("PATH".into(), "/a:/b".into())
            ]
        );
        assert_eq!(
            args,
            vec!["cc", "-m64", "/x/libLean.a", "-o", "/out", "a\"b"]
        );
        let u = undefined_symbols(
            "rust-lld: error: undefined symbol: l_Lean_foo\n>>> referenced by x.o\n          rust-lld: error: undefined symbol: slean_lean_l_bar\n",
        );
        assert_eq!(
            u.into_iter().collect::<Vec<_>>(),
            vec!["l_Lean_foo".to_string(), "slean_lean_l_bar".to_string()]
        );
    }
}
