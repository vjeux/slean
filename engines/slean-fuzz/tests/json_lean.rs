//! spec 003 FR18, spec 002 FR41: `Json.parse` (slean-lean's port of Lean/Data/Json/Parser.lean)
//! answers every input as stock Lean v4.37.0's does: the same value (printed with
//! `Json.compress`) or the same error text, its offset included. So do the two other readers of
//! `slean_base::json`, which make no Lean object: `P::skip` and `Tree::of`. The inputs are the JSON suite's
//! seeds, their deterministic mutations (`slean_fuzz::run::input`), and nestings deep enough to
//! have overflowed a recursive parser's stack; stock Lean (spec 004 FR71)
//! reads them all in one `lean --run`. `SLEAN_FUZZ_CASES=N` compares N mutations instead of the
//! default.

use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonApi as _};
use slean_base::json::{P, Tree};
use slean_fuzz::{run, seeds};
use slean_lean::data::data::json::{compress, jarr, jobj, jstr};

/// Reads `<file>`'s inputs (each its byte length, a newline, then its bytes) and writes, for
/// each, `ok <Json.compress j>` or `err <message>` the same way to stdout.
const DRIVER: &str = r#"import Lean.Data.Json
open Lean

partial def records (b : ByteArray) (i : Nat) (acc : Array String) : Array String :=
  if i ≥ b.size then acc else
  let rec len (j n : Nat) : Nat × Nat :=
    if b[j]! == 10 then (n, j + 1) else len (j + 1) (n * 10 + (b[j]!.toNat - 48))
  let (n, start) := len i 0
  records b (start + n) (acc.push (String.fromUTF8! (b.extract start (start + n))))

def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args[0]!
  let out ← IO.getStdout
  for s in records b 0 #[] do
    let r := match Json.parse s with
      | .ok j => "ok " ++ j.compress
      | .error e => "err " ++ e
    out.putStr s!"{r.utf8ByteSize}\n{r}"
"#;

/// slean's answer to `s`, as the driver prints stock Lean's.
fn slean(s: &str) -> String {
    let r = slean_lean::data::data::json_parse::parse(lean_obj::LString::new(s));
    match r.view() {
        ExceptView::Ok { a0 } => {
            format!("ok {}", compress(a0.clone()).as_str())
        }
        ExceptView::Error { a0 } => format!("err {}", a0.as_str()),
    }
}

/// Lean's `Json` of `t`.
fn json_of(t: &Tree<'_>) -> Json {
    match t {
        Tree::Null => Json::null(),
        Tree::Bool(b) => Json::bool(*b),
        Tree::Number(n) => Json::num(slean_lean::data::data::json_parse::number(*n)),
        Tree::Text(s) => jstr(s),
        Tree::Array(v) => jarr(v.iter().map(json_of).collect()),
        Tree::Object(v) => jobj(v.iter().map(|(k, v)| (&**k, json_of(v))).collect()),
    }
}

/// The answers of `P::skip` and `Tree::of` to `s`, as the driver prints stock Lean's; of what's deep, only the errors.
fn without_lean(s: &str, deep: bool) -> [Option<String>; 2] {
    let mut p = P::of_text(s, 0);
    let error = |e| format!("err {e}");
    let skipped = p.skip().and_then(|()| p.end()).err().map(error);
    let tree = match Tree::of(s) {
        Ok(t) if deep => {
            drop(t);
            None
        }
        Ok(t) => Some(format!("ok {}", compress(json_of(&t)).as_str())),
        Err(e) => Some(error(e)),
    };
    [skipped, tree]
}

/// Inputs nested deeper than a recursive parser's stack holds, balanced and not.
fn deep() -> Vec<String> {
    let n = 200_000;
    vec![
        format!("{}{}", "[".repeat(n), "]".repeat(n)),
        format!("{}1{}", "{\"a\":".repeat(n), "}".repeat(n)),
        format!("{}{}", "[".repeat(n), "]".repeat(n - 1)),
        format!("{}0{}", "[{\"k\":".repeat(n / 2), "}]".repeat(n / 2)),
        format!("{}x", "[".repeat(n)),
        format!("{}1,2]]", "[".repeat(n)),
        format!(
            "{}{}",
            "{\"a\":[".repeat(n / 2),
            "1,{\"b\":2,\"b\":3}]}".repeat(n / 2)
        ),
    ]
}

/// Whether `s` has a number that ends the process before Lean v4.36.0, stock Lean's as slean's: `10 ^ n` for an exponent
/// `n` past 32 bits (`lean_nat_pow`).
fn ends_the_process(s: &str) -> bool {
    let past_32_bits = |after: &str| {
        let after = after.strip_prefix('+').unwrap_or(after);
        let end = after.find(|c: char| !c.is_ascii_digit());
        let digits = after[..end.unwrap_or(after.len())].trim_start_matches('0');
        !digits.is_empty() && digits.parse::<u32>().is_err()
    };
    slean_test_env::MINOR < 36 && s.split(['e', 'E']).skip(1).any(past_32_bits)
}

#[test]
fn json_parse_matches_lean() {
    let Some(root) = slean_test_env::stock_lean() else {
        return;
    };
    let seeds = seeds::json();
    let cases: usize = std::env::var("SLEAN_FUZZ_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3000);
    let mut inputs: Vec<String> = (0..run::fixed_cases(&seeds) + cases)
        .map(|i| String::from_utf8_lossy(&run::input("json", &seeds, i)).into_owned())
        .collect();
    inputs.extend(deep());
    inputs.retain(|s| !ends_the_process(s));
    let dir = std::env::temp_dir().join(format!("slean-fuzz-json-lean-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut file = Vec::new();
    for s in &inputs {
        file.extend_from_slice(format!("{}\n", s.len()).as_bytes());
        file.extend_from_slice(s.as_bytes());
    }
    std::fs::write(dir.join("inputs"), &file).unwrap();
    std::fs::write(dir.join("Driver.lean"), DRIVER).unwrap();
    let out = std::process::Command::new(root.join("bin/lean"))
        .arg("--run")
        .arg("Driver.lean")
        .arg("inputs")
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lean --run: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut answers = Vec::new();
    let mut rest = out.stdout.as_slice();
    while !rest.is_empty() {
        let nl = rest.iter().position(|&b| b == b'\n').unwrap();
        let n: usize = std::str::from_utf8(&rest[..nl]).unwrap().parse().unwrap();
        answers.push(String::from_utf8(rest[nl + 1..nl + 1 + n].to_vec()).unwrap());
        rest = &rest[nl + 1 + n..];
    }
    assert_eq!(answers.len(), inputs.len(), "one answer per input");
    let mut differ = 0;
    for (i, (s, stock)) in inputs.iter().zip(&answers).enumerate() {
        let ours = slean(s);
        let deep = s.len() >= 200_000;
        for (reader, answer) in ["skip", "Tree"].iter().zip(without_lean(s, deep)) {
            let ok = stock.starts_with("ok ") && (deep || *reader == "skip");
            let is = answer.as_deref();
            assert_eq!(
                is,
                (!ok).then_some(stock.as_str()),
                "{reader} of input {i}: {s:.300?}"
            );
        }
        if *stock != ours {
            differ += 1;
            if differ <= 10 {
                let show = |t: &str| t.chars().take(300).collect::<String>();
                eprintln!(
                    "input {i} ({} bytes): {:?}\n  stock: {}\n  slean: {}",
                    s.len(),
                    show(s),
                    show(stock),
                    show(&ours)
                );
            }
        }
    }
    eprintln!("{} inputs, {differ} answered differently", inputs.len());
    assert_eq!(differ, 0, "Json.parse answers differently from stock Lean");
    let _ = std::fs::remove_dir_all(&dir);
}
