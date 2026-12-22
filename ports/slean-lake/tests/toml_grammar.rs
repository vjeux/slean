//! spec 031 FR113: Lake's TOML grammar in native Rust against stock Lake. Every file of the golden
//! (`data/toml-golden.tsv`: the toml-test suite Lean v4.36.0 carries, slean's edge cases and bad
//! `lakefile.toml`s, each with what stock Lean v4.36.0's `Lake.Toml.loadToml` makes of it, printed
//! by `data/toml-golden.lean`) parses as Lake's grammar parses it: the parse error at its line and
//! column with its message, or a parse that succeeds where Lake's does (its table or elaboration
//! errors are checked end to end, through the toolchain, by `cargo xtask lake-catalog-check`). The
//! grammar is std only and included here on its own, so this test needs no Lean runtime.

#[allow(dead_code)] // what slean-lake uses of it and this test does not
#[path = "../src/toml/read/grammar.rs"]
mod grammar;

fn esc_bytes(bs: &[u8]) -> String {
    let mut s = String::new();
    for &b in bs {
        match b {
            b'\\' => s.push_str("\\\\"),
            b'\t' => s.push_str("\\t"),
            b'\n' => s.push_str("\\n"),
            b'\r' => s.push_str("\\r"),
            32..=126 => s.push(b as char),
            _ => s.push_str(&format!("\\x{b:02x}")),
        }
    }
    s
}

fn unesc_bytes(s: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            match b[i + 1] {
                b'\\' => out.push(b'\\'),
                b't' => out.push(b'\t'),
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b'x' => {
                    let h = std::str::from_utf8(&b[i + 2..i + 4]).unwrap();
                    out.push(u8::from_str_radix(h, 16).unwrap());
                    i += 4;
                    continue;
                }
                c => panic!("bad escape \\{}", c as char),
            }
            i += 2;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    out
}

/// spec 031 FR113: each golden file's parse is Lake's: the same parse error (position and
/// message), or none where Lake parses it.
#[test]
fn toml_files_parse_as_lakes_grammar_parses_them() {
    let golden = include_str!("data/toml-golden.tsv");
    let (mut mismatches, mut parse_errors, mut checked) = (Vec::new(), 0, 0);
    for line in golden.lines() {
        let mut cols = line.splitn(3, '\t');
        let (file, input, want) = (
            cols.next().unwrap(),
            cols.next().unwrap(),
            cols.next().unwrap(),
        );
        let Ok(input) = String::from_utf8(unesc_bytes(input)) else {
            assert_eq!(want, "invalid-utf8", "{file}");
            continue;
        };
        // `mkInputContext`'s `crlfToLf`.
        let input = input.replace("\r\n", "\n");
        checked += 1;
        let ok = match grammar::parse(&input) {
            Err((pos, e)) => {
                parse_errors += 1;
                let (l, c) = grammar::line_col(&input, pos);
                let got = format!("err {}", esc_bytes(format!("{l}:{c}-_:EK::{e}").as_bytes()));
                (got == want).then_some(()).ok_or(got)
            }
            // A parse error is the only message with its full range kept (`K`).
            Ok(_)
                if want.starts_with("ok ")
                    || (want.starts_with("err ") && !want.contains(":EK:")) =>
            {
                Ok(())
            }
            Ok(_) => Err("parses".into()),
        };
        if let Err(got) = ok {
            mismatches.push(format!("{file}\n  lake:  {want}\n  slean: {got}"));
        }
    }
    assert!(
        checked >= 590 && parse_errors >= 200,
        "{checked} files, {parse_errors} parse errors"
    );
    assert!(
        mismatches.is_empty(),
        "{} of {checked} differ:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}
