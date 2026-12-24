//! Step 136 (spec 031 FR133): each job says what stock Lake's says, and nothing that another job has said. Lake reports a
//! module's warnings about its imports with the module, and with its `:irArts`, which asks for them; none of the jobs that
//! follow those does.

use super::{comparable, reference_lake, run_in, write};
use std::path::Path;

/// The builds, one after the other.
const BUILDS: [&[&str]; 4] = [
    &["build"],
    &["build"],
    &[
        "build",
        "-v",
        "+A:c",
        "+A:c.o",
        "+A:c.o.export",
        "+A:c.o.noexport",
    ],
    &["build", "A:static", "A:shared", "a"],
];

/// What is wrong with those of a library, not of the module system, that imports a package which says it wants to be.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let said_by = |side: &str, lake: &Path, env: &[(&str, &str)]| -> Result<_, String> {
        let ws = scratch.join(side).join("w");
        for (name, text) in [
            (
                "d/lakefile.toml",
                "name = \"d\"\nrequiresModuleSystem = true\n[[lean_lib]]\nname = \"D\"\n",
            ),
            ("d/D.lean", "module\npublic def D.x := 1\n"),
            ("lean-toolchain", crate::util::TOOLCHAIN_FILE),
            (
                "lakefile.toml",
                "name = \"a\"\ndefaultTargets = [\"a\"]\n[[require]]\nname = \"d\"\npath = \"d\"\n\
                 [[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"a\"\nroot = \"Main\"\n",
            ),
            ("A.lean", "import D\ndef A.y := D.x\n"),
            (
                "Main.lean",
                "import A\ndef main : IO Unit := IO.println A.y\n",
            ),
        ] {
            write(&ws.join(name), text)?;
        }
        BUILDS
            .map(|args| run_in(&ws, lake, args, env).map(|o| comparable(&o, &ws)))
            .into_iter()
            .collect::<Result<Vec<_>, String>>()
    };
    // (what slean doesn't do says nothing: it writes no C, and compiles one object for both ways to export)
    let warns = |said: &(i32, Vec<String>)| -> (i32, Vec<String>) {
        let its = |l: &&String| l.starts_with('⚠') || l.starts_with("warning: ");
        (said.0, said.1.iter().filter(its).cloned().collect())
    };
    let stock = said_by("stock", &reference_lake()?, &[super::REFERENCE])?;
    // (Lake has a job for that from v4.36.0 on)
    let with = match slean_base::lean_release::MINOR < 36 {
        true => "Replayed A",
        false => "Ran A:irArts",
    };
    let warned = |l: &String| l.starts_with('⚠') && l.contains(with);
    if !stock.iter().any(|(_, said)| said.iter().any(warned)) {
        return Err(format!("stock Lake warns of nothing: {stock:#?}"));
    }
    let mut wrong = Vec::new();
    for (side, pack) in [("packs", "1"), ("no-packs", "0")] {
        let own = said_by(side, lake, &[sysroot, ("SLEAN_PACK", pack)])?;
        for ((own, stock), args) in own.iter().zip(&stock).zip(BUILDS) {
            if warns(own) != warns(stock) {
                wrong.push(format!(
                    "SLEAN_PACK={pack}, {args:?}: slean {:#?}\nstock Lake {:#?}",
                    warns(own),
                    warns(stock)
                ));
            }
        }
    }
    Ok(wrong)
}
