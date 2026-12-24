//! Step 137 (spec 031 FR128, spec 017 DEC-10): stock Lake and slean by turns in one workspace, with Lake's artifact cache. An
//! edit is made and taken back, and each build ends with the program that the sources say. What slean restores of a module that
//! stock Lake built says where the module's C is: else stock Lake takes the module's code for still to come, and runs `leanir`,
//! which finds none to generate. And a file of the module's that's missing beside the others isn't passed over when its object is made.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// Whether stock Lake builds, the cache's setting in the package's configuration (without one it's read and not written), what
/// the module's function adds and its constant is, and whether its `.ir` goes first.
const BUILDS: [(bool, Option<bool>, u32, bool); 11] = [
    (true, None, 1, false),
    (false, Some(true), 1, false),
    (false, Some(true), 2, false),
    (false, None, 1, false),
    (true, None, 1, false),
    (true, Some(true), 3, false),
    (false, Some(true), 3, true),
    (false, None, 1, false),
    (true, None, 1, false),
    (false, Some(false), 2, false),
    (true, None, 2, false),
];

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names, and with stock Lake's between them.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    for (kind, head, public) in [("module", "module\n", "public "), ("plain", "", "")] {
        let ws = scratch.join(kind);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        let import = format!("{head}{public}import S.A\n");
        write(
            &ws.join("S/B.lean"),
            &format!("{import}@[noinline] {public}def g (n : Nat) : Nat := f n + c\n"),
        )?;
        write(
            &ws.join("Main.lean"),
            "import S.B\ndef main : IO Unit := IO.println s!\"{g 0}\"\n",
        )?;
        let cache = ws.join("cache").display().to_string();
        for (i, build) in BUILDS.into_iter().enumerate() {
            let (stock, cached, n, no_ir) = build;
            let cached = cached.map_or(String::new(), |c| format!("enableArtifactCache = {c}\n"));
            write(
                &ws.join("lakefile.toml"),
                &format!(
                    "name = \"s\"\ndefaultTargets = [\"s\"]\n{cached}\n[[lean_lib]]\nname = \"S\"\nglobs = [\"S.+\"]\n\n\
                     [[lean_exe]]\nname = \"s\"\nroot = \"Main\"\n"
                ),
            )?;
            write(
                &ws.join("S/A.lean"),
                &format!(
                    "{head}@[noinline] {public}def f (n : Nat) : Nat := n + {n}\n@[noinline] {public}def c : Nat := {n}\n"
                ),
            )?;
            if no_ir {
                let _ = std::fs::remove_file(ws.join(".lake/build/lib/lean/S/A.ir"));
            }
            let who = if stock { REFERENCE } else { sysroot };
            let env = [("LAKE_CACHE_DIR", cache.as_str()), who];
            let built = run_in(&ws, lake, &["build"], &env)?;
            let says = match built.code {
                0 => run_in(&ws, &ws.join(".lake/build/bin/s"), &[], &[])?.out,
                _ => String::new(),
            };
            // (`c` and `f 0`)
            if says.trim() != (2 * n).to_string() {
                wrong.push(format!(
                    "{kind}, build {i}, {build:?}: exit {}, the program says {says:?}\n{}{}",
                    built.code, built.out, built.err
                ));
                break;
            }
        }
    }
    Ok(wrong)
}
