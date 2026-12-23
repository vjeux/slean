//! Step 107, the rest (spec 017 FR45): modules named like the files of another, `«b.c»` and `«b.trace»` beside `b`, and two
//! whose names differ in the quotes alone. Each is edited in turn, and each build is as stock Lake's: what it built,
//! what it said, and the values that an importer of all of them reads, which are those in the sources. Then a build
//! where the last build of one module left its record in the place of another's, which was edited: that one is
//! built again.
//!
//! Red first: any mix of the kinds of files counted as one module's, so `b.c.trace`, the record of `«b.c»`, was taken for
//! one of `b`'s. A build of `b` removed it with its own, and the next build made `«b.c»` again, and all that
//! imports it.
//!
//! Once more, with fewer edits, in a package whose `leanLibDir` ends with a slash, as Lake allows: a module's files are at
//! `lib/lean//S/A.trace` then. Read as `/S/A`, that would be a file outside of the package. So in both packages the records
//! of slean's builds have to be in the modules' packs, and none a file beside them.

use super::{Outcome, comparable, reference_lake, run_in, write};
use std::path::Path;

/// The modules, and where their sources are.
const MODULES: [(&str, &str); 9] = [
    ("b", "b"),
    ("«b.c»", "b.c"),
    ("b.c", "b/c"),
    ("«b.trace»", "b.trace"),
    ("«b.olean»", "b.olean"),
    ("«b.slean»", "b.slean"),
    ("«b.c.hash»", "b.c.hash"),
    ("D.e", "D/e"),
    ("«D.e»", "D.e"),
];

/// Writes module `i`, whose value is `value`.
fn module(ws: &Path, i: usize, value: usize) -> Result<(), String> {
    let text =
        format!("def v{i} : Nat := {value}\ntheorem is{i} : v{i} = {value} := by native_decide\n");
    write(&ws.join(format!("{}.lean", MODULES[i].1)), &text)
}

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names, with packs and with `SLEAN_PACK=0`.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let mut wrong = package(&scratch.join("plain"), lake, sysroot, "", MODULES.len())?;
    let slash = "leanLibDir = \"lib/lean/\"\n";
    let with_slash = package(&scratch.join("slash"), lake, sysroot, slash, 2)?;
    wrong.extend(with_slash.into_iter().map(|w| format!("{slash}{w}")));
    Ok(wrong)
}

/// [`wrong`], of the package with the lines `config` in its configuration, the first `edits` modules edited.
fn package(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
    config: &str,
    edits: usize,
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let stock = reference_lake()?;
    let sides: [(&str, &Path, &[(&str, &str)]); 3] = [
        ("stock", &stock, &[]),
        ("packs", lake, &[sysroot]),
        ("no-packs", lake, &[sysroot, ("SLEAN_PACK", "0")]),
    ];
    let mut wrong = Vec::new();
    let mut values: [usize; MODULES.len()] = std::array::from_fn(|i| i + 1);
    let names = MODULES.map(|(name, _)| name);
    let list = |of: &str| {
        let each: Vec<String> = (0..MODULES.len()).map(|i| format!("{of}{i}")).collect();
        each.join(", ")
    };
    let toml = format!(
        "name = \"w\"\n{config}defaultTargets = [\"All\"]\n[[lean_lib]]\nname = \"All\"\nroots = [\"All\", \"{}\"]\n",
        names.join("\", \"")
    );
    for (side, ..) in sides {
        let ws = scratch.join(side);
        write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
        write(&ws.join("lakefile.toml"), &toml)?;
        let all = format!(
            "import {}\n#eval [{}]\n",
            names.join("\nimport "),
            list("v")
        );
        write(&ws.join("All.lean"), &all)?;
        for (i, value) in values.iter().enumerate() {
            module(&ws, i, *value)?;
        }
    }
    let mut build = |what: &str, values: &[usize]| -> Result<(), String> {
        let mut first: Option<Outcome> = None;
        for (side, lake, env) in sides {
            let ws = scratch.join(side);
            let o = run_in(&ws, lake, &["build"], env)?;
            let reads = o.out.contains(&format!("All.lean:10:0: {values:?}\n"));
            let as_first = first
                .as_ref()
                .is_none_or(|f| comparable(f, &scratch.join("stock")) == comparable(&o, &ws));
            if !reads || !as_first {
                let text = |o: &Outcome| format!("exit {}\n{}{}", o.code, o.out, o.err);
                let stocks = first.as_ref().map(text).unwrap_or_default();
                wrong.push(format!("{side}, {what}: {}stock's: {stocks}", text(&o)));
            }
            first.get_or_insert(o);
        }
        Ok(())
    };
    build("from nothing", &values)?;
    build("nothing changed", &values)?;
    for i in 0..edits {
        values[i] += 100;
        for (side, ..) in sides {
            module(&scratch.join(side), i, values[i])?;
        }
        build(&format!("{} edited", names[i]), &values)?;
    }
    values[0] += 100;
    for (side, ..) in sides {
        let ws = scratch.join(side);
        module(&ws, 0, values[0])?;
        let lib = ws.join(".lake/build/lib/lean");
        // (a pack holds its module's record)
        let kind = if side == "packs" { "slean" } else { "trace" };
        let (from, to) = (
            lib.join(format!("b.c.{kind}")),
            lib.join(format!("b.{kind}")),
        );
        std::fs::copy(&from, &to).map_err(|e| format!("{}: {e}", from.display()))?;
    }
    build("the record of «b.c» in the place of b's", &values)?;
    build("nothing changed again", &values)?;
    let lib = scratch.join("packs/.lake/build/lib/lean");
    for dir in [lib.join("b"), lib.join("D"), lib] {
        let files = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        for file in files.flatten().map(|f| f.path()) {
            let its = file.extension().and_then(|x| x.to_str());
            if matches!(its, Some("trace" | "hash")) {
                wrong.push(format!("not in its module's pack: {}", file.display()));
            }
        }
    }
    Ok(wrong)
}
