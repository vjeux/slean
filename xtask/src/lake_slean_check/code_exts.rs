//! Step 140 (spec 015 FR98): a module that changes Lean's list of environment extensions (`persistentEnvExtensionsRef`), in
//! ways that Lean's own extensions don't notice, as with stock Lake; and in ways that put something else in the place of the
//! one with a module's functions, where slean's `lean` doesn't write the module (DIFFERENCES.md).

use super::{REFERENCE, copy_tree, run_in, write};
use std::path::Path;

/// What the module makes of the list, and whether Lean's own extensions are what they were. `alike` is an extension of the
/// module's, whose entries are functions with their bodies exchanged.
const CHANGES: [(&str, bool); 5] = [
    (
        "all.filter (·.name == alike) ++ all.filter (·.name != alike)",
        true,
    ),
    ("all.filter (·.name != alike)", true),
    ("all.push { all.back! with name := ``declMapExt }", false),
    ("all.filter (·.name != ``declMapExt)", false),
    (
        "all.filterMap fun e => if e.name == ``declMapExt then (all.find? (·.name == alike)).map ({ · with name := ``declMapExt }) else some e",
        false,
    ),
];

/// What is wrong with the builds by `lake`, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let package = crate::util::repo_root().join("tests/soundness/packages/extension_names");
    let taken = std::fs::read_to_string(package.join("Taken.lean"));
    let taken = taken.map_err(|e| format!("{}: {e}", package.display()))?;
    let (text, _) = taken
        .split_once("run_cmd (persistentEnvExtensionsRef.modify")
        .ok_or("the module that changes the list doesn't any more")?;
    let mut wrong = Vec::new();
    for (i, (change, stays)) in CHANGES.into_iter().enumerate() {
        for (side, who) in [("stock", REFERENCE), ("slean", sysroot)] {
            let ws = scratch.join(format!("{side}-{i}"));
            copy_tree(&package, &ws)?;
            write(&ws.join("lean-toolchain"), crate::util::TOOLCHAIN_FILE)?;
            let command = format!(
                "run_cmd (persistentEnvExtensionsRef.modify fun all => {change} : IO Unit)\n"
            );
            write(&ws.join("Taken.lean"), &format!("{text}{command}"))?;
            let built = run_in(&ws, lake, &["build"], &[who, ("SLEAN_CDN", "0")])?;
            let said = format!("{}{}", built.out, built.err);
            let ran = match built.code {
                0 => run_in(&ws, &ws.join(".lake/build/bin/Main"), &[], &[])?.code,
                _ => -1,
            };
            let named = "its environment extension `Lean.IR.declMapExt` isn't Lean's own";
            let right = match (stays, side) {
                (true, _) => ran == 2,
                // (what stock Lean makes of the module is its own affair)
                (false, "stock") => !said.contains(named),
                (false, _) => built.code == 1 && said.contains(named),
            };
            if !right {
                wrong.push(format!(
                    "{side}, `{change}`: exit {}, the program returns {ran}\n{said}",
                    built.code
                ));
            }
        }
    }
    Ok(wrong)
}
