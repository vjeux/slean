//! `cargo xtask errors-alone`: what ends `lean`'s process in the middle of a module ends that module alone in a
//! `lake build` (spec 044 FR10), on a toolchain of the release's profile.
//!
//! The profile matters. A release cannot unwind (spec 010 DEC-4), and the toolchains that the other checks run on
//! can: where those unwind to a handler and the build goes on, a release has to end the module's session, or it
//! ends `lake` and every module with it. So a toolchain of any other profile is refused here, not checked.

use crate::util::{Args, repo_root};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  errors-alone --toolchain DIR
      spec 044 FR10: `lake build` with the toolchain DIR, one of the release's profile (`cargo xtask slean
      --lto`, or an unpacked release), of 24 healthy modules beside 7 whose run ends in the middle, each in a
      way of its own: an error of the interpreter's in a thunk, an action, a macro and a compiled loop, a
      string that is no UTF-8, a stack that overflows, a size no machine has. The 24 are built, and each of
      the others says its own error.
";

/// The healthy modules, some of which are still running when the others end.
const HEALTHY: usize = 24;

/// Each module whose run ends in the middle: its text, after `import Lean` and `missing`, a function without an
/// implementation; and what its error says.
const ENDING: &[(&str, &str, &str)] = &[
    (
        "Thunk",
        "theorem t : (Thunk.mk fun _ => missing 3).get = 3 := by native_decide\n",
        "native implementation of external declaration 'missing'",
    ),
    (
        "Action",
        "#eval show IO Unit from do IO.println s!\"{missing 3}\"\n",
        "native implementation of external declaration 'missing'",
    ),
    (
        "Macro",
        "open Lean in\nmacro \"one\" : term => do\n  let xs := (List.range 3).map fun x => x + missing x\n  return Syntax.mkNatLit xs.length\n#check one\n",
        "native implementation of external declaration 'missing'",
    ),
    (
        "Loop",
        "@[noinline] def step (n : Nat) : Nat := missing n\ndef loop : Nat → Nat → Nat\n  | 0, s => step s\n  | n + 1, s => loop n (s + n % 7)\ntheorem t : loop 100000 0 = 3 := by native_decide\n",
        "native implementation of external declaration 'missing'",
    ),
    (
        "Text",
        "unsafe def text (n : Nat) : String := @String.ofByteArray (ByteArray.mk #[0xff, 0xfe, n.toUInt8]) lcProof\n#eval show IO Unit from do IO.println (unsafe text 3)\n",
        "UTF-8",
    ),
    (
        "Overflow",
        "partial def deep (n : Nat) : Nat := 1 + deep (n + 1)\n#eval deep 0\n",
        "tack overflow",
    ),
    (
        "Size",
        "@[noinline] def size (n : Nat) : Nat := (ByteArray.emptyWithCapacity (1 <<< n)).size\n#eval size 60\n",
        "INTERNAL PANIC: out of memory",
    ),
];

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain"])?;
    args.check(&["toolchain"])?;
    let toolchain = args.value("toolchain").ok_or("--toolchain DIR")?;
    let toolchain = PathBuf::from(toolchain)
        .canonicalize()
        .map_err(|e| format!("{toolchain}: {e}"))?;
    let said = check(&toolchain, &repo_root().join("target/errors-alone"))?;
    println!("errors-alone: OK, {said}");
    Ok(())
}

/// [`USAGE`]'s check in the directory `dir`: what held, or what did not.
pub fn check(toolchain: &Path, dir: &Path) -> Result<String, String> {
    let profile = std::fs::read_to_string(toolchain.join("slean-profile.txt")).unwrap_or_default();
    if profile.trim() != "release" {
        return Err(format!(
            "{}: a build of the profile `{}`, which can unwind: it says nothing about a release (`cargo xtask slean --lto` builds one like it)",
            toolchain.display(),
            profile.trim()
        ));
    }
    let _ = std::fs::remove_dir_all(dir);
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap_or(dir))
            .and_then(|()| std::fs::write(&path, text))
            .map_err(|e| format!("{}: {e}", path.display()))
    };
    write(
        "lakefile.toml",
        "name = \"x\"\ndefaultTargets = [\"X\"]\n\n[[lean_lib]]\nname = \"X\"\nglobs = [\"X.+\"]\n",
    )?;
    for (name, text, _) in ENDING {
        let missing = "@[extern \"no_such_function\"] opaque missing (n : Nat) : Nat";
        write(
            &format!("X/{name}.lean"),
            &format!("import Lean\n{missing}\n{text}"),
        )?;
    }
    for i in 0..HEALTHY {
        write(
            &format!("X/Healthy{i}.lean"),
            &format!("#eval IO.sleep {}\ntheorem h : {i} = {i} := rfl\n", 100 * i),
        )?;
    }
    let lake = toolchain
        .join("bin")
        .join(if cfg!(windows) { "lake.exe" } else { "lake" });
    let out = users_command(&lake)
        .arg("build")
        .current_dir(dir)
        .env("SLEAN_CDN", "0")
        .output()
        .map_err(|e| format!("{}: {e}", lake.display()))?;
    let text = [out.stdout, out.stderr].map(|t| String::from_utf8_lossy(&t).into_owned());
    wrong(out.status.code(), &text.concat()).map_or_else(
        || {
            Ok(format!(
                "{HEALTHY} healthy modules built beside {} that ended in the middle",
                ENDING.len()
            ))
        },
        |wrong| Err(format!("{wrong}\n{}", text.concat())),
    )
}

/// What is wrong with a build that exited with `code` and said `text`.
fn wrong(code: Option<i32>, text: &str) -> Option<String> {
    // each module's part: `✖ [3/20] Building X.Thunk (2s)` or `✔ [4/20] Built X.Healthy1 (1s)`, and what follows
    let mut parts: Vec<(&str, String)> = Vec::new();
    for l in text.lines() {
        let started = l.split_once("] ").and_then(|(_, what)| {
            let name = what
                .strip_prefix("Building X.")
                .or_else(|| what.strip_prefix("Built X."))?;
            name.split(' ').next()
        });
        match (started, parts.last_mut()) {
            (Some(name), _) => parts.push((name, format!("{l}\n"))),
            (None, Some((_, part))) => *part += &format!("{l}\n"),
            (None, None) => {}
        }
    }
    let of = |name: &str| parts.iter().find(|(n, _)| *n == name).map(|(_, part)| part);
    let mut wrong = Vec::new();
    // (as Lake exits when a module failed)
    if code != Some(1) {
        wrong.push(format!("`lake build` ended with {code:?}, not 1"));
    }
    let healthy: Vec<String> = (0..HEALTHY).map(|i| format!("Healthy{i}")).collect();
    let lost: Vec<&str> = healthy
        .iter()
        .map(String::as_str)
        .filter(|name| !of(name).is_some_and(|part| part.contains("] Built ")))
        .collect();
    if !lost.is_empty() {
        wrong.push(format!(
            "{} of {HEALTHY} healthy modules not built: {}",
            lost.len(),
            lost.join(", ")
        ));
    }
    for (name, _, says) in ENDING {
        if !of(name).is_some_and(|part| part.contains(says)) {
            wrong.push(format!("X.{name} does not say \"{says}\""));
        }
    }
    (!wrong.is_empty()).then(|| wrong.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A build's output in which every healthy module is built and every other one says its error.
    fn right() -> String {
        let mut text = String::new();
        for i in 0..HEALTHY {
            text += &format!("✔ [{i}/31] Built X.Healthy{i} (1s)\n");
        }
        for (name, _, says) in ENDING {
            text += &format!("✖ [30/31] Building X.{name} (1s)\nerror: {says}\n");
        }
        text
    }

    /// spec 044 FR10: a build is wrong that ended with another code, lost a healthy module, or gave one module's
    /// error to another; `Healthy1` is not taken for `Healthy10`.
    #[test]
    fn a_build_is_right_when_only_the_ending_modules_failed() {
        let text = right();
        assert_eq!(wrong(Some(1), &text), None);
        let of = |code, text: &str| wrong(code, text).unwrap_or_default();
        assert!(of(Some(134), "").contains("24 of 24 healthy modules not built"));
        assert!(of(None, &text).contains("ended with None"));
        let lost = of(
            Some(1),
            &text.replace("Built X.Healthy1 ", "Building X.Healthy1 "),
        );
        assert_eq!(lost, "1 of 24 healthy modules not built: Healthy1");
        let silent = text.replace("error: INTERNAL PANIC: out of memory\n", "");
        assert_eq!(
            of(Some(1), &silent),
            "X.Size does not say \"INTERNAL PANIC: out of memory\""
        );
    }

    /// A toolchain that can unwind is refused, not checked.
    #[test]
    fn a_toolchain_of_another_profile_is_refused() {
        let d = std::env::temp_dir().join(format!("slean-errors-alone-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        for profile in ["gate\n", ""] {
            std::fs::write(d.join("slean-profile.txt"), profile).unwrap();
            let why = check(&d, &d.join("work")).unwrap_err();
            assert!(why.contains("can unwind"), "{why}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }
}
