//! Step 141 (spec 015 FR92): functions `f` whose module declares an `f._boxed` too, which stock Lake compiled, with their
//! module's shared library loaded and without it. Lean's compiler makes a boxed version of some of them, for which the
//! library has the same symbol as for the declared one.

use super::{REFERENCE, run_in, write};
use std::path::Path;

/// The functions: a name, a type, what one computes of its argument `x`, what the one declared as its `_boxed` does, an
/// argument, and what comes out.
const FUNCTIONS: [[&str; 6]; 3] = [
    ["list", "List Nat", "1 :: x", "100 :: x", "[]", "[1]"],
    ["nat", "Nat", "x + 1", "x + 100", "1", "2"],
    ["word", "UInt32", "x + 1", "x + 100", "1", "2"],
];

/// The module `of` with each function twice, once exported under a name for C, its declarations marked `public` or not.
fn functions(of: &str, public: &str) -> String {
    let mut text = format!("namespace {of}\n");
    for [name, ty, value, boxed, ..] in FUNCTIONS {
        for (by, attr) in [
            ("", String::new()),
            ("ByName", format!(", export {of}_{name}")),
        ] {
            text += &format!(
                "@[noinline{attr}] {public}def {name}{by} (x : {ty}) : {ty} := {value}\n{public}def {name}{by}._boxed (x : {ty}) : {ty} := {boxed}\n"
            );
        }
    }
    text + &format!("end {of}\n")
}

/// `#eval`s of each function of `of`, called and passed on, and what they print by the definitions.
fn calls(of: &str) -> (String, String) {
    let (mut text, mut right) = (String::new(), String::new());
    for [name, _, _, _, arg, out] in FUNCTIONS {
        for f in [format!("{of}.{name}"), format!("{of}.{name}ByName")] {
            text += &format!("#eval {f} {arg}\n#eval [{arg}].map {f}\n");
            right += &format!("{out}\n[{out}]\n");
        }
    }
    (text, right)
}

/// What is wrong with what slean's `lean` beside `lake` says, whose toolchain `sysroot` names.
pub(super) fn wrong(
    scratch: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(scratch);
    let lakefile =
        "name = \"names\"\n[[lean_lib]]\nname = \"Plain\"\n[[lean_lib]]\nname = \"Module\"\n";
    let (plain, right) = calls("Plain");
    let (module, module_right) = calls("Module");
    let signatures =
        format!("module\nimport Module\nset_option compiler.checkMeta false\n{module}");
    let files = [
        ("lakefile.toml", lakefile.to_string()),
        ("Plain.lean", functions("Plain", "")),
        (
            "Module.lean",
            format!("module\n{}", functions("Module", "public ")),
        ),
        ("UsesPlain.lean", format!("import Plain\n{plain}")),
        ("UsesModule.lean", format!("module\nmeta import Module\n{module}")),
        ("UsesSignatures.lean", signatures.clone()),
        (
            "Closure.lean",
            "import Plain\n@[noinline] def twice (f : UInt32 → UInt32) (x : UInt32) : UInt32 := f (f x)\n#eval twice Plain.word 1\n"
                .to_string(),
        ),
    ];
    for (file, text) in &files {
        write(&scratch.join(file), text)?;
    }
    let built = run_in(
        scratch,
        lake,
        &["build", "Plain:shared", "Module:shared"],
        &[REFERENCE],
    )?;
    if built.code != 0 {
        return Err(format!("{}{}", built.out, built.err));
    }
    let two = "Closure.lean:3:0: error: cannot tell which function `Plain.word._boxed` is: the module `Plain` declares one";
    // The file has nobody's code here, and what the library's calls by one of these names can't be told.
    let no_code: Vec<String> = (signatures.lines().enumerate())
        .filter(|(_, l)| l.starts_with("#eval"))
        .map(|(i, _)| {
            format!(
                "UsesSignatures.lean:{}:0: error: Could not find native",
                i + 1
            )
        })
        .collect();
    let lib = scratch.join(".lake/build/lib");
    let modules = lib.join("lean").to_string_lossy().into_owned();
    let lean = lake.with_file_name(format!("lean{}", std::env::consts::EXE_SUFFIX));
    let (prefix, suffix) = (std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
    let mut wrong = Vec::new();
    for (of, uses, code, says) in [
        ("Plain", "UsesPlain.lean", 0, vec![right]),
        ("Module", "UsesModule.lean", 0, vec![module_right]),
        ("Module", "UsesSignatures.lean", 1, no_code),
        ("Plain", "Closure.lean", 1, vec![two.to_string()]),
    ] {
        let library = lib.join(format!("{prefix}names_{of}{suffix}"));
        for load in [Some(format!("--load-dynlib={}", library.display())), None] {
            let args: Vec<&str> = load.as_deref().into_iter().chain([uses]).collect();
            let env = [sysroot, ("LEAN_PATH", modules.as_str())];
            let ran = run_in(scratch, &lean, &args, &env)?;
            let missing: Vec<&String> = says.iter().filter(|s| !ran.out.contains(*s)).collect();
            if ran.code != code || !missing.is_empty() {
                wrong.push(format!(
                    "{args:?}: exit {}, without {missing:?}:\n{}{}",
                    ran.code, ran.out, ran.err
                ));
            }
        }
    }
    Ok(wrong)
}
