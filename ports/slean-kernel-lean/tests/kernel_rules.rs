//! The rules of the kernel that supported Lean versions have differently (spec 036 FR12): a Lean file for each,
//! with the answers of every version, the same on `main` and on every version branch.

use slean_base::lean_release::VERSION;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The rules' files, by name.
fn rules() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/kernel_rules");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("the rules' directory")
        .map(|e| e.expect("a file").path())
        .filter(|p| p.extension().is_some_and(|x| x == "lean"))
        .collect();
    files.sort();
    files
}

/// The answers of Lean `version` that `text`, a rule's `.expected` file, records: the lines after the header
/// `# Lean <versions>` that names it.
fn answers<'a>(text: &'a str, version: &str) -> Option<&'a str> {
    text.split("# Lean ").skip(1).find_map(|section| {
        let (versions, answers) = section.split_once('\n')?;
        versions
            .split(", ")
            .any(|v| v == version)
            .then_some(answers)
    })
}

/// What `lean` prints on the rule's file.
fn asked(lean: &Path, file: &Path) -> String {
    let out = Command::new(lean)
        .arg(file.file_name().expect("a name"))
        .current_dir(file.parent().expect("a directory"))
        .output()
        .expect("run lean");
    let text = String::from_utf8(out.stdout).expect("UTF-8");
    text + &String::from_utf8_lossy(&out.stderr)
}

/// Each rule's file answers with `lean` as [`VERSION`] does.
fn answer_as_this_version(lean: &Path) {
    let rules = rules();
    assert!(!rules.is_empty());
    for file in rules {
        let recorded = file.with_extension("expected");
        let text = std::fs::read_to_string(&recorded).expect("the rule's answers");
        let answers = answers(&text, VERSION).unwrap_or_else(|| {
            panic!(
                "{} has no answers of Lean {VERSION}: add what its own `lean` prints on the file",
                recorded.display()
            )
        });
        assert_eq!(asked(lean, &file), answers, "{}", file.display());
    }
}

/// spec 036 FR12: slean's kernel has each rule as the Lean release of its branch, in a declaration's check and
/// inside an inductive type's block: a merge of `main` once put v4.36's rules back into v4.37's branch
/// (GitHub #22, #25, #33).
#[test]
fn the_kernel_has_the_rules_of_its_lean_version() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    answer_as_this_version(&toolchain.join("bin/lean"));
}

/// spec 036 FR12: the answers recorded for this branch's release are its stock Lean's.
#[test]
fn the_answers_recorded_are_stock_leans() {
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    answer_as_this_version(&stock.join("bin/lean"));
}

/// spec 036 FR12: every rule's file has the answers of the same releases, each release's once, and two releases
/// at least answer it differently.
#[test]
fn every_rule_has_the_answers_of_every_release() {
    let mut releases: Option<Vec<String>> = None;
    for file in rules() {
        let text = std::fs::read_to_string(file.with_extension("expected")).expect("its answers");
        let headers = text.lines().filter_map(|l| l.strip_prefix("# Lean "));
        let mut found: Vec<String> = headers
            .flat_map(|h| h.split(", "))
            .map(str::to_string)
            .collect();
        found.sort();
        let all = releases.get_or_insert_with(|| found.clone());
        assert_eq!(&found, all, "{}", file.display());
        assert!(found.windows(2).all(|w| w[0] != w[1]), "{}", file.display());
        let mut sections: Vec<&str> = text
            .split("# Lean ")
            .skip(1)
            .filter_map(|s| s.split_once('\n').map(|(_, answers)| answers))
            .collect();
        let n = sections.len();
        sections.sort_unstable();
        sections.dedup();
        assert!(n > 1 && sections.len() == n, "{}", file.display());
    }
}
