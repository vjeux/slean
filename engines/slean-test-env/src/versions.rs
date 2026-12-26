//! Lean files that supported Lean releases answer differently, each with every release's answers (spec 036 FR11, FR12):
//! the same files and answers on `main` and on every version branch, so that a branch that gets another release's
//! rule by a merge fails. Beside `<rule>.lean`, `<rule>.expected` has a section for each answer: the header
//! `# Lean <releases>`, then what those releases' stock Lean prints on the file.

use slean_base::lean_release::ANSWERS_AS;
use std::path::{Path, PathBuf};

/// The rules' files at `dir`, by name.
fn rules(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("the rules' directory")
        .map(|e| e.expect("a file").path())
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no rules at {}", dir.display());
    files
}

/// The sections of a rule's answers: the releases and what they print.
fn sections(text: &str) -> impl Iterator<Item = (&str, &str)> {
    text.split("# Lean ")
        .skip(1)
        .filter_map(|section| section.split_once('\n'))
}

/// What `lean` prints on the rule's file.
fn asked(lean: &Path, file: &Path) -> String {
    let out = crate::tools::users_command(lean)
        .arg(file.file_name().expect("a name"))
        .current_dir(file.parent().expect("a directory"))
        .output()
        .expect("run lean");
    let text = String::from_utf8(out.stdout).expect("UTF-8");
    text + &String::from_utf8_lossy(&out.stderr)
}

/// Checks that `lean` answers each rule's file at `dir` as this branch's Lean does (as Lean [`ANSWERS_AS`]), slean's or stock Lean.
pub fn answers_as_its_release(dir: &Path, lean: &Path) {
    for file in rules(dir) {
        let recorded = file.with_extension("expected");
        let text = std::fs::read_to_string(&recorded).expect("the rule's answers");
        let (_, answers) = sections(&text)
            .find(|(releases, _)| releases.split(", ").any(|v| v == ANSWERS_AS))
            .unwrap_or_else(|| {
                panic!(
                    "{} has no answers of Lean {ANSWERS_AS}: add what its own `lean` prints on the file",
                    recorded.display()
                )
            });
        assert_eq!(asked(lean, &file), answers, "{}", file.display());
    }
}

/// Checks that every rule's file at `dir` has the answers of the same releases, each release's once, and that two
/// releases at least answer it differently.
pub fn has_every_release_s_answers(dir: &Path) {
    let mut all: Option<Vec<String>> = None;
    for file in rules(dir) {
        let text = std::fs::read_to_string(file.with_extension("expected")).expect("its answers");
        let mut found: Vec<String> = sections(&text)
            .flat_map(|(releases, _)| releases.split(", "))
            .map(str::to_string)
            .collect();
        found.sort();
        assert!(found.windows(2).all(|w| w[0] != w[1]), "{}", file.display());
        assert_eq!(
            &found,
            all.get_or_insert_with(|| found.clone()),
            "{}",
            file.display()
        );
        let mut answers: Vec<&str> = sections(&text).map(|(_, answers)| answers).collect();
        let n = answers.len();
        answers.sort_unstable();
        answers.dedup();
        assert!(n > 1 && answers.len() == n, "{}", file.display());
    }
}
