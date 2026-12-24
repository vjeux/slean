//! Step 133 (spec 017 FR60, spec 031 FR117): an edit is taken back, and Lake's artifact cache has the module as it was: the
//! program runs what its sources say, as after each build by stock Lake, and a build with nothing to do compiles nothing. What
//! Lake knows of an object lies beside the object, not in the module's pack, which comes back out of the cache.

use super::{Outcome, REFERENCE, count, run_in, write};
use std::path::Path;

/// Whether Lake's artifact cache is on, what the module adds, and another text of the program. A line like the one before is a
/// build with nothing to do.
const BUILDS: [(bool, u32, &str); 11] = [
    (false, 2, "one"),
    (true, 2, "one"),
    (true, 1, "one"),
    (true, 1, "one"),
    (true, 2, "two"),
    (true, 2, "two"),
    (true, 1, "three"),
    (true, 3, "three"),
    (true, 3, "three"),
    (true, 1, "four"),
    (true, 2, "four"),
];

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut wrong = Vec::new();
    // (stock Lake finds no module whose code is generated later once it has taken that from its cache)
    let later = "leanOptions = { compiler.postponeCompile = true }\n";
    for (side, own, options) in [
        ("stock", false, ""),
        ("slean", true, ""),
        ("slean, code generated later", true, later),
    ] {
        let ws = scratch.join(side.replace([',', ' '], "-"));
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        let cache = ws.join("cache").display().to_string();
        let mut before = None;
        for (i, build) in BUILDS.into_iter().enumerate() {
            let (cached, n, text) = build;
            let config = format!(
                "name = \"e\"\ndefaultTargets = [\"e\"]\nenableArtifactCache = {cached}\n\n\
                 [[lean_lib]]\nname = \"E\"\nglobs = [\"E.+\"]\n{options}\n\
                 [[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n"
            );
            let module = format!("module\n@[noinline] public def f (n : Nat) : Nat := n + {n}\n");
            let main =
                format!("import E.A\ndef main : IO Unit := IO.println s!\"{text} {{f 0}}\"\n");
            for (file, text) in [
                ("lakefile.toml", config),
                ("E/A.lean", module),
                ("Main.lean", main),
            ] {
                write(&ws.join(file), &text)?;
            }
            let who = if own { sysroot } else { REFERENCE };
            let env = [("LAKE_CACHE_DIR", cache.as_str()), ("SLEAN_CDN", "0"), who];
            let built = run_in(&ws, lake, &["build"], &env)?;
            let ran = run_in(&ws, &ws.join(".lake/build/bin/e"), &[], &[])?;
            let idle = before == Some(build) && count(&built, "Built") > 0;
            if built.code != 0 || ran.out.trim() != format!("{text} {n}") || idle {
                let text = |o: &Outcome| format!("exit {}\n{}{}", o.code, o.out, o.err);
                let (built, ran) = (text(&built), text(&ran));
                wrong.push(format!("{side}, build {i}, {build:?}: {built}{ran}"));
            }
            before = Some(build);
        }
    }
    Ok(wrong)
}
