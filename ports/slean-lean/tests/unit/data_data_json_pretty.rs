//! `slean_lean::data::data::json::pretty`, laid out without its `Format` (spec 031 FR116),
//! against `Format.pretty (Json.render j)` (the crate's library has no unit-test target: spec 004
//! FR34).

use lean_obj::{LString, Nat};
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::Json;
use slean_lean::data::data::json::{pretty, render};
use slean_lean::data::data::json_parse::parse;

/// A small deterministic generator (xorshift64*).
struct Gen(u64);

impl Gen {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn string(&mut self) -> String {
        const PIECES: [&str; 12] = [
            "a",
            "lean",
            "Mathlib.Order.Basic",
            "x y",
            "\\n",
            "\\\"",
            "\\\\",
            "é",
            "∀ x",
            "\\u0001",
            "/path/to/.lake/build/lib/lean/Mathlib/Order/Basic.olean",
            "",
        ];
        let n = self.below(6);
        let mut s = String::from("\"");
        for _ in 0..n {
            s.push_str(PIECES[self.below(PIECES.len() as u64) as usize]);
        }
        s.push('"');
        s
    }
    fn number(&mut self) -> String {
        const NUMS: [&str; 10] = [
            "0",
            "7",
            "-3",
            "1500",
            "1.5",
            "-0.25",
            "1e10",
            "2.5E-3",
            "123456789012345678901234567890",
            "1.000",
        ];
        NUMS[self.below(NUMS.len() as u64) as usize].to_string()
    }
    /// A JSON text of nesting at most `depth`.
    fn json(&mut self, depth: u32) -> String {
        let pick = if depth == 0 {
            self.below(4)
        } else {
            self.below(7)
        };
        match pick {
            0 => ["null", "true", "false"][self.below(3) as usize].to_string(),
            1 => self.number(),
            2 | 3 => self.string(),
            4 => {
                let n = self.below(5);
                let items: Vec<String> = (0..n).map(|_| self.json(depth - 1)).collect();
                format!("[{}]", items.join(", "))
            }
            _ => {
                let n = self.below(6);
                let mut fields = Vec::new();
                for i in 0..n {
                    const KEYS: [&str; 7] = ["a", "lean", "Mathlib.Order", "é", "∀ x", "x y", ""];
                    let key = format!("{}{i}", KEYS[self.below(KEYS.len() as u64) as usize]);
                    fields.push(format!("\"{key}\": {}", self.json(depth - 1)));
                }
                format!("{{{}}}", fields.join(", "))
            }
        }
    }
}

fn parsed(text: &str) -> Json {
    match parse(LString::new(text)).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => panic!("{text}: {}", a0.as_str()),
    }
}

fn format_pretty(j: &Json, w: u64) -> String {
    slean_init::core_data::init::data::format::basic::pretty(
        render(j.clone()),
        &Nat::from_u64(w),
        Nat::small(0),
        Nat::small(0),
    )
    .as_str()
    .to_string()
}

/// spec 031 FR116: `Json.pretty` gives `Format.pretty (Json.render j) w`'s text for any value and
/// width: two thousand generated values (objects, whose keys come out in reverse order, arrays,
/// numbers, strings with escapes and characters wider than a byte, nested up to six deep) at
/// widths from 0 to 1000, and a Lake setup file's shape.
#[test]
fn json_pretty_lays_out_as_format_pretty() {
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let widths = [0, 1, 2, 5, 10, 20, 40, 60, 79, 80, 81, 100, 120, 1000];
    for case in 0..2000 {
        let text = g.json(6);
        let j = parsed(&text);
        for &w in &widths {
            let got = pretty(j.clone(), &Nat::from_u64(w));
            assert_eq!(
                got.as_str(),
                format_pretty(&j, w),
                "case {case}, width {w}: {text}"
            );
        }
    }
    let arts: Vec<String> = (0..300)
        .map(|i| {
            format!(
                "\"Mathlib.Module{i}\": {{\"olean\": \"/w/.lake/build/lib/lean/Mathlib/Module{i}.olean\", \"ilean\": \"/w/.lake/build/lib/lean/Mathlib/Module{i}.ilean\"}}"
            )
        })
        .collect();
    let setup = format!(
        "{{\"plugins\": [], \"package\": \"mathlib\", \"options\": {{\"maxSynthPendingDepth\": 3, \"weak.linter.style.longFile\": 1500, \"pp.unicode.fun\": true}}, \"name\": \"Mathlib.A\", \"isModule\": false, \"importArts\": {{{}}}, \"dynlibs\": []}}",
        arts.join(", ")
    );
    let j = parsed(&setup);
    assert_eq!(
        pretty(j.clone(), &Nat::from_u64(80)).as_str(),
        format_pretty(&j, 80)
    );
}
