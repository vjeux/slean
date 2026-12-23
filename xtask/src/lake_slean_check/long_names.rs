//! Step 119 (spec 031 FR131): modules with names as long as stock Lake builds them.

use std::path::Path;
use std::time::Duration;

/// What `lake build` says of a module of each kind, the names as long as Lean's own temporary files leave room for
/// (`….olean.tmp.<process>`, `….olean.private.tmp.<process>`, a process's number having up to 7 digits), built
/// from nothing, built again unchanged, and built once more with the long plain module changed — that last one
/// stock Lake refuses, its `.olean.private.hash` being longer than a filesystem takes — with slean's `lake`
/// against stock's: what is wrong. The plain module is built alone first, since stock Lake itself
/// races there: a sibling that makes the shared directory before the plain module clears its
/// hashes makes stock's first build fail too.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    // (Before v4.36.0 stock Lake looks for the plain module's `.olean.private.hash` at its first build too.)
    let longest = if slean_base::lean_release::MINOR < 36 {
        236
    } else {
        237
    };
    let (plain, of_a_module) = ("A".repeat(longest), "B".repeat(229));
    let files = [
        ("lean-toolchain", crate::util::TOOLCHAIN_FILE.to_string()),
        (
            "lakefile.toml",
            format!(
                "name = \"w\"\ndefaultTargets = [\"U\"]\n\n[[lean_lib]]\nname = \"U\"\nroots = [\"U\", \"{plain}\", \"{of_a_module}\"]\n"
            ),
        ),
        (&format!("{plain}.lean"), "def a : Nat := 3\n".into()),
        (
            &format!("{of_a_module}.lean"),
            "module\npublic def b : Nat := 4\n".into(),
        ),
        (
            "U.lean",
            format!("import {plain}\nimport {of_a_module}\n#eval (a, b)\n"),
        ),
    ];
    let built = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<_, String> {
        let ws = scratch.join(side);
        for (name, text) in &files {
            super::write(&ws.join(name), text)?;
        }
        let mut runs = Vec::new();
        for i in 0..4 {
            if i == 3 {
                super::write(&ws.join(format!("{plain}.lean")), "def a : Nat := 5\n")?;
            }
            let args: Vec<&str> = match i {
                0 => vec!["build", plain.as_str()],
                _ => vec!["build"],
            };
            let (code, out) = super::left_tasks::run(
                &ws,
                &ws.join("log.txt"),
                lake,
                &args,
                env,
                Duration::from_secs(300),
            )?;
            let built = out.lines().filter(|l| l.contains("] Built ")).count();
            let said = out
                .lines()
                .filter(|l| l.contains("U.lean:") || l.starts_with("error: "));
            let said: Vec<String> = said.map(str::to_string).collect();
            if i < 3 && code != Some(0) {
                return Ok(Err(format!("exit {code:?}:\n{out}")));
            }
            runs.push((code, built, said));
        }
        Ok(Ok(runs))
    };
    let stock = built("stock", &super::reference_lake()?, &[])??;
    if stock[0].1 != 1 || stock[1].1 != 2 || stock[1].2.len() != 1 || stock[2].1 != 0 {
        return Err(format!("stock Lake: {stock:?}"));
    }
    let mut wrong = Vec::new();
    let no_pack: &[(&str, &str)] = &[sysroot, ("SLEAN_PACK", "0")];
    for (side, env) in [("packs", &no_pack[..1]), ("no-packs", no_pack)] {
        let own = built(side, lake, env)?;
        if own.as_ref() != Ok(&stock) {
            wrong.push(format!("{side}: {own:?}; stock Lake: {stock:?}"));
        }
    }
    Ok(wrong)
}
