//! Lake's TOML grammar in Rust against Lake itself: every file of the toml-test suite that Lake's
//! tests carry (`tests/lake/tests/toml/tests` in the Lean checkout, `target/lean4` by default or
//! `SLEAN_LEAN4_SRC`) must give the parse error Lean v4.36.0's Lake gives, position and message,
//! or parse when Lake's parser accepts it. The expectations (`data/toml-golden.tsv`) come from
//! `data/toml-golden.lean` run by the release `lean`.

use slean_build::lake::toml::grammar::{line_col, parse};
use std::path::PathBuf;

fn lean_src() -> Option<PathBuf> {
    let p = std::env::var_os("SLEAN_LEAN4_SRC")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/lean4"));
    p.join("tests/lake/tests/toml/tests").is_dir().then_some(p)
}

/// spec 031 FR5: the toml-test suite parses and elaborates as Lake's TOML does.
#[test]
fn toml_test_suite_matches_lake() {
    let Some(src) = lean_src() else {
        eprintln!("skipped: no Lean checkout (set SLEAN_LEAN4_SRC)");
        return;
    };
    let golden = include_str!("data/toml-golden.tsv");
    let mut mismatches = Vec::new();
    let mut checked = 0;
    for line in golden.lines() {
        let (file, want) = line.split_once('\t').unwrap();
        if want == "invalid-utf8" {
            continue;
        }
        let bytes = std::fs::read(src.join(file)).unwrap();
        let input = String::from_utf8(bytes).unwrap().replace("\r\n", "\n");
        let got = match parse(&input) {
            Ok(_) => match slean_build::lake::toml::load(&input) {
                Ok(_) => None,
                Err(errs) => {
                    let (pos, msg) = &errs[0];
                    let (l, c) = line_col(&input, *pos);
                    Some(format!("elab {l}:{c} {msg}").replace('\n', "\\n"))
                }
            },
            Err((pos, e)) => {
                let (l, c) = line_col(&input, pos);
                Some(format!("parse {l}:{c} {e}").replace('\n', "\\n"))
            }
        };
        checked += 1;
        let ok = match &got {
            Some(g) => g == want,
            None => want == "ok",
        };
        if !ok {
            mismatches.push(format!(
                "{file}\n  lake:  {want}\n  slean: {}",
                got.as_deref().unwrap_or("parses")
            ));
        }
    }
    assert!(checked > 400, "only {checked} files checked");
    assert!(
        mismatches.is_empty(),
        "{} of {checked} differ:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

/// Bad (and some good) `lakefile.toml` files against the messages Lean v4.36.0's `lake env true`
/// prints for them (`data/lakefile-toml-golden.tsv`: the file with `\n` escapes, a tab, the
/// `error: ` lines without that prefix joined by U+0001; empty when Lake accepts the file).
/// spec 031 FR5.
#[test]
fn lakefile_toml_errors_match_lake() {
    let golden = include_str!("data/lakefile-toml-golden.tsv");
    let mut mismatches = Vec::new();
    for line in golden.lines() {
        let (input, want) = line.split_once('\t').unwrap();
        let input = format!("{}\n", input.replace("\\n", "\n"));
        let got = match slean_build::lake::toml::decode::load_toml_config(&input, "lakefile.toml") {
            Ok(_) => String::new(),
            Err(e) => e.join("\u{1}"),
        };
        if got != want {
            mismatches.push(format!("{input:?}\n  lake:  {want:?}\n  slean: {got:?}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} differ:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}
