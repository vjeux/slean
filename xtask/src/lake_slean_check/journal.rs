//! Step 113 (spec 031 FR129): what a build writes in the project's journal for each module whose files it
//! changed. `C` imports `A`; `A` and `B` import `Z`.

use super::{run_in, write};
use serde_json::Value;
use std::path::Path;

const LAKEFILE: &str = "name = \"w\"\ndefaultTargets = [\"L\"]\n\n[[lean_lib]]\nname = \"L\"\nroots = [\"A\", \"B\", \"C\", \"Z\"]\n";
const A: &str = "import Z\ndef a : Nat := 1\ntheorem a_eq : a = 1 := rfl\n";
const B: &str = "import Z\ndef b : Nat := 1\n";

/// A step: the files it writes, how `lake build` ends, and the lines of the journal it adds, in any order: for
/// each, its module, whether that had files before, and what changed.
type Step = (
    &'static [(&'static str, &'static str)],
    i32,
    &'static [&'static str],
);

/// Each edit from the one before it.
const STEPS: &[Step] = &[
    (
        &[
            ("A", A),
            ("B", B),
            ("C", "import A\ndef c : Nat := a\n"),
            ("Z", "def z : Nat := 1\n"),
        ],
        0,
        &[
            "A: all: it had no files",
            "B: all: it had no files",
            "C: all: it had no files",
            "Z: all: it had no files",
        ],
    ),
    // Nothing changed; then a comment, which moves nothing.
    (&[], 0, &[]),
    (&[("B", "import Z\ndef b : Nat := 1\n-- the end\n")], 0, &[]),
    // A lemma, at the end and in the middle. `C` is built again too, into what it was.
    (
        &[(
            "A",
            "import Z\ndef a : Nat := 1\ntheorem a_eq : a = 1 := rfl\ntheorem more : a = 1 := rfl\n",
        )],
        0,
        &["A: more, at more"],
    ),
    (
        &[(
            "A",
            "import Z\ndef a : Nat := 1\ntheorem more : a = 1 := rfl\ntheorem a_eq : a = 1 := rfl\n",
        )],
        0,
        &["A: at a_eq more"],
    ),
    // A simp lemma: an entry of a table that is read whole.
    (
        &[(
            "A",
            "import Z\ndef a : Nat := 1\n@[simp] theorem a_eq : a = 1 := rfl\n",
        )],
        0,
        &["A: all: Lean.Meta.simpExtension"],
    ),
    // A name that `B` has.
    (
        &[(
            "A",
            "import Z\ndef a : Nat := 1\n@[simp] theorem a_eq : a = 1 := rfl\ndef b : Nat := 1\n",
        )],
        0,
        &["A: all: another module has b"],
    ),
    // One that ends in an error: its files are gone. Repaired, it has none before.
    (&[("A", "import Z\ndef a : Nat := no\n")], 1, &[]),
    (&[("A", A)], 0, &["A: all: it had no files"]),
    // `B` is built again, into what it was, and has no files while `A` gets a name of its own: `B`'s line says
    // that anything may differ.
    (
        &[("B", "import Z\ndef b : Nat := 1\n#eval IO.sleep 3000\n")],
        0,
        &[],
    ),
    (
        &[
            ("Z", "/-- One. -/\ndef z : Nat := 1\n"),
            (
                "A",
                "import Z\ndef a : Nat := 1\ntheorem a_eq : a = 1 := rfl\ndef b : Nat := 1\n",
            ),
        ],
        0,
        &["A: b, at b", "B: all: another module has b", "Z: z, at z"],
    ),
];

/// What the journal says otherwise.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    let _ = std::fs::remove_dir_all(root);
    let journal = root.join(".lake").join("build").join("slean-changes.jsonl");
    write(&root.join("lakefile.toml"), LAKEFILE)?;
    let (mut wrong, mut before) = (Vec::new(), 0);
    // The content that the journal says each file has.
    let mut now = std::collections::HashMap::new();
    for (i, (files, code, says)) in STEPS.iter().enumerate() {
        for (module, text) in *files {
            write(&root.join(format!("{module}.lean")), text)?;
        }
        let o = run_in(root, lake, &["build"], &[sysroot])?;
        if o.code != *code {
            wrong.push(format!(
                "build {i} exits with {}, not {code}: {}",
                o.code, o.out
            ));
        }
        let text = std::fs::read_to_string(&journal).unwrap_or_default();
        let mut said = Vec::new();
        for line in text[before..].lines() {
            let line: Value = serde_json::from_str(line).map_err(|e| format!("{line}: {e}"))?;
            let (file, old) = (
                line["file"].to_string(),
                line["old"].as_str().map(str::to_string),
            );
            if old.is_some() && old != now.get(&file).cloned() {
                wrong.push(format!(
                    "build {i}: {file} was {old:?}, not {:?}",
                    now.get(&file)
                ));
            }
            now.insert(
                file.clone(),
                line["new"].as_str().unwrap_or_default().to_string(),
            );
            said.push(of(&line));
        }
        before = text.len();
        said.sort();
        if said != *says {
            wrong.push(format!("build {i}: {said:?}, not {says:?}"));
        }
        // What a build that ended in the middle of a line leaves.
        if i == 3 {
            std::fs::write(&journal, format!("{text}{{\"file\":\".lake/bu"))
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(wrong)
}

/// The line `line` as [`STEPS`] writes it: the names that differ, `at` those that only moved.
fn of(line: &Value) -> String {
    let file = line["file"].as_str().unwrap_or_default();
    let module = Path::new(file)
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    if let Some(why) = line["all"].as_str() {
        return format!("{module}: all: {why}");
    }
    let names = |key: &str| -> Vec<String> {
        let names = line[key].as_array().into_iter().flatten();
        let mut names: Vec<_> = names
            .filter_map(|n| n[1].as_str().map(str::to_string))
            .collect();
        names.sort();
        names
    };
    let mut says = names("declared");
    says.extend(names("entries"));
    says.sort();
    says.dedup();
    let at = names("ranges");
    if !at.is_empty() {
        says.push(format!("at {}", at.join(" ")));
    }
    format!("{module}: {}", says.join(", "))
}
