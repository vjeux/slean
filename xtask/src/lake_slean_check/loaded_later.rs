//! Step 142 (spec 003 FR25): shared libraries that a file loads itself (`Lean.loadDynlib`), of which two have a function of one
//! name in C. A library's function that calls another module's by its name runs what the definitions say, whichever libraries
//! are there, and since when. Stock Lean runs the first one that has the name, or ends where none has (DIFFERENCES.md).
//! And one that slean refuses once it's loaded, which is gone then ([`refused`]).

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

/// C code that has the address of one of Lake's functions in its read-only data, which slean can't change (spec 015 FR18).
#[cfg(target_os = "linux")]
const FIXED: &str = "__asm__(\".section .rodata\\n.p2align 3\\n.quad l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime\\n.text\\n\");
void *late_fixed(void *n) { return n; }
";

/// What is wrong where a file goes on after the error of such a library's load: a second load is refused, too, and the library's
/// functions are nobody's.
#[cfg(target_os = "linux")]
fn refused(scratch: &Path, lean: &Path, sysroot: (&str, &str)) -> Result<Option<String>, String> {
    write(&scratch.join("fixed.c"), FIXED)?;
    let args = [
        "-shared",
        "-fPIC",
        "-Wl,-z,notext",
        "-o",
        "fixed.so",
        "fixed.c",
    ];
    let made = std::process::Command::new("cc")
        .args(args)
        .current_dir(scratch)
        .output();
    let made = made.map_err(|e| format!("cc: {e}"))?;
    if !made.status.success() {
        return Err(String::from_utf8_lossy(&made.stderr).into_owned());
    }
    let file = scratch.join("fixed.so").display().to_string();
    let text = format!(
        "import Lean\n@[extern \"late_fixed\"] opaque fixed : Nat → Nat\nrun_cmd\n  for _ in [1, 2] do\n    let said ← try Lean.loadDynlib {file:?}; pure \"loaded\" catch e => e.toMessageData.toString\n    Lean.logInfo said\n#eval fixed 5\n"
    );
    write(&scratch.join("Fixed.lean"), &text)?;
    let ran = run_in(scratch, lean, &["Fixed.lean"], &[sysroot])?;
    let twice = ran.out.matches("can't be led to its definition").count() == 2;
    let nobodys = "Could not find native implementation of external declaration 'fixed'";
    let right = twice && ran.out.contains(nobodys);
    Ok((!right).then(|| {
        format!(
            "a library that is refused: exit {}:\n{}{}",
            ran.code, ran.out, ran.err
        )
    }))
}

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
    #[cfg(target_os = "linux")]
    wrong.extend(refused(scratch, &lean, sysroot)?);
    Ok(wrong)
}
