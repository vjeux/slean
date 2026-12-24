//! Step 142 (spec 003 FR25): shared libraries that a file loads itself (`Lean.loadDynlib`), of which two have a function of one
//! name in C. A library's function that calls another module's by its name runs what the definitions say, whichever libraries
//! are there, and since when. Stock Lean runs the first one that has the name, or ends where none has (DIFFERENCES.md).

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// The modules. `Calls` calls a function of `Meant`'s by the name that it's exported under and one by its symbol, and `Other`
/// has others under these names, which a file that imports `Calls` knows nothing of.
const MODULES: [(&str, &str); 4] = [
    (
        "Meant",
        "@[noinline, export late_name] def Meant.exported (n : Nat) : Nat := n + 1\n@[noinline] def Meant.plain (n : Nat) : Nat := n + 10\n",
    ),
    (
        "Calls",
        "import Meant\n@[noinline] def Calls.exported (n : Nat) : Nat := Meant.exported n\n@[noinline] def Calls.plain (n : Nat) : Nat := Meant.plain n\n",
    ),
    (
        "Other",
        "@[noinline, export late_name] def Other.exported (n : Nat) : Nat := n + 2\n@[noinline, export lp_late_Meant_plain] def Other.plain (n : Nat) : Nat := n + 20\n",
    ),
    (
        "First",
        "@[noinline] def First.f (n : Nat) : Nat := n * 3\n",
    ),
];

/// What a file does before it calls the functions of `Calls`: libraries that it loads, and code that runs between.
const BEFORE: [(&str, &[&str]); 6] = [
    ("the module's own library", &["Meant", "Calls"]),
    ("another's first", &["Other", "Meant", "Calls"]),
    (
        "another's first, once a library's code has run",
        &["First", "#eval First.f 1", "Other", "Meant", "Calls"],
    ),
    ("another's alone", &["Other", "Calls"]),
    ("nobody's", &["Calls"]),
    (
        "nobody's, and then another's",
        &[
            "Calls",
            "#eval (fun (b : Bool) => if b then Calls.exported else Calls.plain) true 1",
            "Other",
        ],
    ),
];

/// What is wrong with what slean's `lean` beside `lake` says, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let mut lakefile = "name = \"late\"\n".to_string();
    let mut libraries = vec!["build".to_string()];
    for (module, text) in MODULES {
        lakefile += &format!("[[lean_lib]]\nname = \"{module}\"\n");
        libraries.push(format!("{module}:shared"));
        write(&scratch.join(format!("{module}.lean")), text)?;
    }
    write(&scratch.join("lakefile.toml"), &lakefile)?;
    let libraries: Vec<&str> = libraries.iter().map(String::as_str).collect();
    let built = run_in(scratch, lake, &libraries, &[REFERENCE])?;
    if built.code != 0 {
        return Err(format!("{}{}", built.out, built.err));
    }
    let lib = scratch.join(".lake/build/lib");
    let modules = lib.join("lean").to_string_lossy().into_owned();
    let lean = lake.with_file_name(format!("lean{}", std::env::consts::EXE_SUFFIX));
    let (prefix, suffix) = (std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
    let mut wrong = Vec::new();
    for (what, steps) in BEFORE {
        let mut text = "import Lean\nimport Calls\nimport First\n".to_string();
        for step in steps {
            text += &match step.starts_with('#') {
                true => format!("{step}\n"),
                false => {
                    let file = lib.join(format!("{prefix}late_{step}{suffix}"));
                    format!("run_cmd Lean.loadDynlib {:?}\n", file.display().to_string())
                }
            };
        }
        text += "#eval (\"called\", Calls.exported 1, Calls.plain 1)\ntheorem right : (Calls.exported 1, Calls.plain 1) = (2, 11) := by native_decide\n";
        write(&scratch.join("Loads.lean"), &text)?;
        let env = [sysroot, ("LEAN_PATH", modules.as_str())];
        let ran = run_in(scratch, &lean, &["Loads.lean"], &env)?;
        if ran.code != 0 || !ran.out.contains("(\"called\", 2, 11)") {
            wrong.push(format!(
                "{what}: exit {}:\n{}{}",
                ran.code, ran.out, ran.err
            ));
        }
    }
    Ok(wrong)
}
