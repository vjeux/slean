//! Step 129 (spec 031 FR135): a package and its dependency say where they keep what they build, say something else between
//! builds, and go back to a directory that has an older version's files. After each step the build says and does what
//! stock Lake's does, and the program prints what the sources say.

use super::{Outcome, comparable, reference_lake, run_in, write};
use std::path::Path;

/// What changed, a line of the package's configuration, one of the dependency's, and the value in its module.
const STEPS: [(&str, &str, &str, u32); 11] = [
    ("Lake's defaults", "", "", 1),
    ("a build directory", "buildDir = \"out\"", "", 1),
    (
        "the dependency's too",
        "buildDir = \"out\"",
        "buildDir = \"made\"",
        2,
    ),
    ("nothing", "buildDir = \"out\"", "buildDir = \"made\"", 2),
    (
        "one for the modules",
        "leanLibDir = \"modules\"",
        "leanLibDir = \"lib/\"",
        3,
    ),
    ("one for the C", "irDir = \"c\"", "irDir = \"c\"", 3),
    ("one for the programs", "binDir = \"programs\"", "", 4),
    ("the defaults again, edited since", "", "", 5),
    ("the defaults, and the first version", "", "", 1),
    (
        "the build directories of before",
        "buildDir = \"out\"",
        "buildDir = \"made\"",
        6,
    ),
    (
        "the dependency's inside the package's",
        "buildDir = \"out\"",
        "buildDir = \"../out/dep\"",
        7,
    ),
];

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names, with packs and with `SLEAN_PACK=0`.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = reference_lake()?;
    let sides: [(&str, &Path, &[(&str, &str)]); 3] = [
        ("stock", &stock, &[]),
        ("packs", lake, &[sysroot]),
        ("no-packs", lake, &[sysroot, ("SLEAN_PACK", "0")]),
    ];
    let mut wrong = Vec::new();
    for (step, own, deps, value) in STEPS {
        let mut first: Option<[Outcome; 2]> = None;
        for (side, lake, env) in sides {
            let ws = scratch.join(side);
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            write(
                &ws.join("lakefile.toml"),
                &format!(
                    "name = \"w\"\ndefaultTargets = [\"app\"]\n{own}\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n\
                     [[lean_lib]]\nname = \"W\"\n\n[[lean_exe]]\nname = \"app\"\nroot = \"Main\"\n"
                ),
            )?;
            write(
                &ws.join("dep/lakefile.toml"),
                &format!("name = \"dep\"\n{deps}\n\n[[lean_lib]]\nname = \"Dep\"\n"),
            )?;
            let w = 10 * value + 1;
            for (file, text) in [
                ("dep/Dep.lean", format!("def dep : Nat := {value}\n")),
                (
                    "W.lean",
                    format!(
                        "import Dep\ndef w : Nat := 10 * dep + 1\ntheorem is : w = {w} := by native_decide\n"
                    ),
                ),
                (
                    "Main.lean",
                    "import W\ndef main : IO Unit := IO.println w\n".into(),
                ),
            ] {
                let file = ws.join(file);
                // (what didn't change keeps its time, as in an editor)
                if std::fs::read_to_string(&file).is_ok_and(|t| t == text) {
                    continue;
                }
                write(&file, &text)?;
            }
            let built = run_in(&ws, lake, &["build"], env)?;
            let ran = run_in(&ws, lake, &["exe", "app"], env)?;
            let of = |both: &[Outcome; 2], side: &str| {
                both.each_ref()
                    .map(|o| comparable(o, &scratch.join(side).join("dep")))
            };
            let both = [built, ran];
            let prints = both[1].out.lines().last() == Some(&w.to_string());
            let as_first = first
                .as_ref()
                .is_none_or(|f| of(f, "stock") == of(&both, side));
            if !prints || !as_first {
                let text = |both: &[Outcome; 2]| {
                    both.each_ref()
                        .map(|o| format!("exit {}\n{}{}", o.code, o.out, o.err))
                        .concat()
                };
                let stocks = first.as_ref().map(text).unwrap_or_default();
                wrong.push(format!("{side}, {step}: {}stock's: {stocks}", text(&both)));
            }
            first.get_or_insert(both);
        }
    }
    Ok(wrong)
}
