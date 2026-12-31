//! spec 040 FR121: how the time that a file takes grows with it. Each kind of file here is written at a size and at twice that, and
//! whoever reads the report compares how much longer the second takes, and how much longer for the reference. (Dec 24: one
//! version's parser looked for a `\` behind each string up to the end of the file. 20,000 strings took 37 s instead of 2, every
//! output was right, and no test was large enough to notice.) Lean's own benchmarks are run beside them as they are.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, ItemResult, OutputMode, Program, Step, Task, Tool};
use crate::machine::busy_beside;
use crate::process::Usage;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// A kind of file: its name, the smaller of its two sizes, and the file at a size.
type Kind = (&'static str, usize, fn(usize) -> String);

const WORDS: &str = " the text of a section, which goes on for a while and has no escape in it";

fn each(n: usize, line: impl Fn(usize) -> String) -> String {
    (0..n).map(line).collect()
}

fn between(n: usize, by: &str, item: impl Fn(usize) -> String) -> String {
    (0..n).map(item).collect::<Vec<_>>().join(by)
}

/// `n` items in lists of ten, a definition each.
fn lists(n: usize, item: impl Fn(usize) -> String) -> String {
    each(n / 10, |i| {
        let items = between(10, ", ", |j| item(10 * i + j));
        format!("def d{i} : List String := [{items}]\n")
    })
}

/// The limits that a deep or long term runs into, lifted: where one side ends at a limit and the other doesn't, they've done different
/// work, and their times say nothing.
const DEEP: &str = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n";

/// What a text is made of, what a file declares, and how deep and how long its terms, its programs and its proofs are.
const KINDS: &[Kind] = &[
    ("strings", 5000, |n| {
        lists(n, |i| format!("\"{i}{WORDS}{WORDS}\""))
    }),
    ("strings with escapes", 5000, |n| {
        lists(n, |i| format!("\"{i}\\n{WORDS}\\t\\\"{WORDS}\""))
    }),
    ("strings past ASCII", 5000, |n| {
        lists(n, |i| format!("\"{i} “{WORDS}” é\""))
    }),
    ("raw strings", 5000, |n| {
        lists(n, |i| format!("r#\"{i}{WORDS} \"x\" \"#"))
    }),
    ("interpolated strings", 400, |n| {
        each(n, |i| {
            format!("def d{i} (x : Nat) : String := s!\"{WORDS}{{x}}{WORDS}{{x + {i}}}\"\n")
        })
    }),
    ("a long string", 60_000, |n| {
        format!("def d : String := \"{}\"\n", WORDS.repeat(n))
    }),
    ("a long string with escapes", 60_000, |n| {
        format!(
            "def d : String := \"{}\"\n",
            format!("{WORDS}\\n").repeat(n)
        )
    }),
    ("a long string with gaps", 60_000, |n| {
        format!(
            "def d : String := \"{}\"\n",
            format!("{WORDS}\\\n   ").repeat(n)
        )
    }),
    ("a long interpolated string", 200, |n| {
        format!(
            "def d (x : Nat) : String := s!\"{}\"\n",
            format!("{WORDS}{{x}}").repeat(n)
        )
    }),
    ("a long comment", 60_000, |n| {
        format!("/-{}-/\ndef x := 1\n", format!("{WORDS} - / \n").repeat(n))
    }),
    ("comments", 40_000, |n| {
        each(n, |i| {
            format!("/- {i}{WORDS} -/\n/- /- {i} -/ -/\n--{WORDS}\n")
        }) + "def x := 1\n"
    }),
    ("a comment in comments", 60_000, |n| {
        format!(
            "{}{WORDS}{}\ndef x := 1\n",
            "/- ".repeat(n),
            " -/".repeat(n)
        )
    }),
    ("comments in a term", 40_000, |n| {
        format!(
            "def x : List Nat := [\n{}  1]\n",
            each(n, |i| format!("  --{WORDS} {i}\n"))
        )
    }),
    ("doc comments", 1500, |n| {
        each(n, |i| format!("/--{WORDS} {i}{WORDS} -/\ndef d{i} := 1\n"))
    }),
    ("a long doc comment", 60_000, |n| {
        format!("/--{}-/\ndef d := 1\n", format!("{WORDS}\n").repeat(n))
    }),
    ("module docs", 4000, |n| {
        each(n, |i| format!("/-!{WORDS} {i}{WORDS} -/\n")) + "def x := 1\n"
    }),
    ("empty lines", 2_000_000, |n| {
        format!("def x := 1\n{}def y := 1\n", "\n".repeat(n))
    }),
    ("a long line", 2_000_000, |n| {
        format!("def x := 1\n{}def y := 1\n", " ".repeat(n) + "\n")
    }),
    ("definitions", 1500, |n| {
        each(n, |i| format!("def d{i} : Nat := {i}\n"))
    }),
    ("definitions of the one before", 1000, |n| {
        "def d0 : Nat := 0\n".to_string()
            + &each(n, |i| format!("def d{} : Nat := d{i} + 1\n", i + 1))
    }),
    ("theorems", 1200, |n| {
        each(n, |i| {
            format!("theorem t{i} : {i} + 1 = {} := rfl\n", i + 1)
        })
    }),
    ("examples", 1200, |n| {
        each(n, |i| format!("example : {i} + 1 = {} := rfl\n", i + 1))
    }),
    ("simp lemmas", 500, |n| {
        "opaque f : Nat → Nat\n".to_string()
            + &each(n, |i| {
                format!("@[simp] theorem t{i} : f {i} + 0 = f {i} := rfl\n")
            })
    }),
    ("instances", 800, |n| {
        "class C (n : Nat) where x : Nat\n".to_string()
            + &each(n, |i| format!("instance i{i} : C {i} := ⟨{i}⟩\n"))
    }),
    ("types with an instance each", 500, |n| {
        each(n, |i| {
            format!("def T{i} := Nat\ninstance : Inhabited T{i} := ⟨(0 : Nat)⟩\n")
        })
    }),
    ("notations", 200, |n| {
        each(n, |i| format!("notation \"tok{i}\" => {i}\n")) + "example := tok1\n"
    }),
    ("macros", 200, |n| {
        each(n, |i| format!("macro \"mac{i}\" : term => `({i})\n")) + "example : Nat := mac1\n"
    }),
    ("attributes", 1000, |n| {
        each(n, |i| {
            format!("def a{i} := 1\nattribute [irreducible] a{i}\n")
        })
    }),
    ("namespaces", 1200, |n| {
        each(n, |i| format!("namespace N{i}\ndef x{i} := 1\nend N{i}\n"))
    }),
    ("namespaces in namespaces", 500, |n| {
        each(n, |i| format!("namespace N{i}\n"))
            + "def x := 1\n"
            + &each(n, |i| format!("end N{}\n", n - 1 - i))
    }),
    ("sections", 800, |n| {
        each(n, |i| {
            format!("section S{i}\nvariable (a{i} : Nat)\ndef x{i} := a{i}\nend S{i}\n")
        })
    }),
    ("opened namespaces", 800, |n| {
        each(n, |i| {
            format!("namespace A{i}\ndef x{i} := 1\nend A{i}\nopen A{i}\n")
        }) + "example := x1\n"
    }),
    ("exports", 800, |n| {
        each(n, |i| {
            format!("namespace M{i}\ndef y{i} := 1\nend M{i}\nexport M{i} (y{i})\n")
        })
    }),
    ("variables", 120, |n| {
        each(n, |i| format!("variable (a{i} : Nat)\n")) + "def x := a1\n"
    }),
    ("options", 2000, |n| {
        each(n, |i| format!("set_option maxRecDepth {}\n", 1000 + i)) + "def x := 1\n"
    }),
    ("long names", 400, |n| {
        let long = between(40, ".", |j| format!("part{j}"));
        each(n, |i| format!("def {long}.x{i} := 1\n"))
    }),
    ("names with spaces", 1500, |n| {
        each(n, |i| format!("def «a name with spaces {i}» := 1\n"))
    }),
    ("a name of many parts", 400, |n| {
        format!("def {} := 1\n", between(n, ".", |i| format!("p{i}")))
    }),
    ("a name of many letters", 200_000, |n| {
        format!("def {} := 1\n", "a".repeat(n))
    }),
    ("structures", 150, |n| {
        each(n, |i| {
            format!("structure S{i} where\n  a : Nat\n  b : Nat\n")
        })
    }),
    ("fields", 60, |n| {
        format!(
            "structure S where\n{}",
            each(n, |i| format!("  f{i} : Nat := {i}\n"))
        )
    }),
    ("constructors", 80, |n| {
        format!(
            "inductive E where\n{}",
            each(n, |i| format!("  | c{i} (a b : Nat)\n"))
        )
    }),
    ("rules of a relation", 100, |n| {
        let rule = |i: usize| {
            format!(
                "  | r{i} {{I : S}} {{a b : Nat}} {{s t : List String}} : I.xs[a]? = some b → I.ys[b]? = some a →\n      R I ([\"(\", \"i{i}\"] ++ s ++ t) (a + {i}) b\n"
            )
        };
        format!(
            "structure S where\n  xs : List Nat\n  ys : List Nat\ninductive R : S → List String → Nat → Nat → Prop where\n{}",
            each(n, rule)
        )
    }),
    ("constants of a type", 250, |n| {
        format!("inductive E where\n{}", each(n, |i| format!("  | c{i}\n")))
    }),
    ("constants of a type with instances", 120, |n| {
        format!(
            "inductive E where\n{}deriving DecidableEq, Repr\n",
            each(n, |i| format!("  | c{i}\n"))
        )
    }),
    // (200 of them take 24 GB in the reference on one thread)
    ("functions of each other", 60, |n| {
        let one = |i: usize| {
            format!(
                "def f{i} : Nat → Nat\n  | 0 => 0\n  | n + 1 => f{} n\n",
                (i + 1) % n
            )
        };
        format!("mutual\n{}end\n", each(n, one))
    }),
    ("functions in a function", 100, |n| {
        format!(
            "def d : Nat := f0\nwhere\n{}",
            each(n, |i| format!("  f{i} : Nat := {i}\n"))
        )
    }),
    ("a list", 400, |n| {
        format!(
            "def d : List Nat := [{}]\n",
            between(n, ", ", |i| i.to_string())
        )
    }),
    // (its numbers are a function each to the compiler, which it goes through after each pass)
    ("a long list", 5000, |n| {
        let numbers = between(n, ", ", |i| (1_355_298 + 7 * i).to_string());
        format!("{DEEP}def d : List Nat := [{numbers}]\n")
    }),
    ("an array of lines", 400, |n| {
        format!(
            "def d : Array Nat := #[\n{}]\n",
            between(n, ",\n", |i| format!("  {i}"))
        )
    }),
    ("a list of pairs", 200, |n| {
        format!(
            "def d : List (Nat × String) := [{}]\n",
            between(n, ", ", |i| format!("({i}, \"a{i}\")"))
        )
    }),
    ("a long number", 20_000, |n| {
        format!("def d : Nat := 1{}\n", "7".repeat(n))
    }),
    ("a long hexadecimal number", 40_000, |n| {
        format!("def d : Nat := 0x1{}\n", "7".repeat(n))
    }),
    ("numbers", 1500, |n| {
        each(n, |i| format!("def d{i} : Nat := 1{}\n", "7".repeat(60)))
    }),
    ("a sum", 600, |n| {
        format!("{DEEP}def d (x : Nat) : Nat := x{}\n", " + x".repeat(n))
    }),
    ("calls in calls", 500, |n| {
        "opaque f : Nat → Nat\n".to_string()
            + &each(n, |i| format!("def d{i} := f (f (f (f (f {i}))))\n"))
    }),
    ("parentheses", 700, |n| {
        format!("{DEEP}def d : Nat := {}1{}\n", "(".repeat(n), ")".repeat(n))
    }),
    ("binders", 200, |n| {
        format!(
            "def e ({} : Nat) : Nat := x0\n",
            between(n, " ", |i| format!("x{i}"))
        )
    }),
    ("functions of functions", 150, |n| {
        format!(
            "{DEEP}def d := {}x0\n",
            each(n, |i| format!("fun (x{i} : Nat) => "))
        )
    }),
    ("let", 100, |n| {
        format!(
            "{DEEP}def d : Nat :=\n{}  x0\n",
            each(n, |i| format!("  let x{i} := {i}\n"))
        )
    }),
    ("statements", 60, |n| {
        format!(
            "{DEEP}def d : IO Unit := do\n{}",
            each(n, |i| format!("  IO.println {i}\n"))
        )
    }),
    ("bound statements", 60, |n| {
        format!(
            "{DEEP}def d : IO Unit := do\n{}",
            each(n, |i| format!("  let x{i} ← pure {i}\n"))
        )
    }),
    ("if", 150, |n| {
        format!(
            "{DEEP}def f (x : Nat) : Nat :=\n{}  0\n",
            each(n, |i| format!("  if x = {i} then {i} else\n"))
        )
    }),
    ("alternatives of numbers", 60, |n| {
        format!(
            "def f : Nat → Nat\n{}  | _ => 0\n",
            each(n, |i| format!("  | {i} => {i}\n"))
        )
    }),
    ("alternatives of strings", 60, |n| {
        format!(
            "def f : String → Nat\n{}  | _ => 0\n",
            each(n, |i| format!("  | \"{i}\" => {i}\n"))
        )
    }),
    ("steps of a proof", 3000, |n| {
        format!(
            "theorem t : True := by\n{}  trivial\n",
            "  skip\n".repeat(n)
        )
    }),
    ("facts in a proof", 250, |n| {
        format!(
            "{DEEP}theorem t : True := by\n{}  trivial\n",
            each(n, |i| format!("  have h{i} : {i} = {i} := rfl\n"))
        )
    }),
    // (each `intro` looks among the names of all the variables for one that isn't there)
    ("variables of one name", 1500, |n| {
        format!(
            "{DEEP}set_option linter.unusedVariables false\ntheorem t : {}True := by\n{}  trivial\n",
            "Nat → ".repeat(n),
            "  intro\n".repeat(n)
        )
    }),
    ("steps of a calculation", 250, |n| {
        format!(
            "{DEEP}theorem t : (1 : Nat) = 1 := calc\n  (1 : Nat) = 1 := rfl\n{}",
            "  _ = 1 := rfl\n".repeat(n)
        )
    }),
    ("a conjunction", 250, |n| {
        format!(
            "{DEEP}theorem t : {} := by simp\n",
            between(n, " ∧ ", |_| "True".to_string())
        )
    }),
    ("rewriting in a deep term", 150, |n| {
        format!(
            "{DEEP}opaque f : Nat → Nat\ntheorem t (x : Nat) : {}x{} = {}x{} := by simp\n",
            "f (0 + ".repeat(n),
            ")".repeat(n),
            "f (".repeat(n),
            ")".repeat(n)
        )
    }),
    ("rewriting in a list", 200, |n| {
        format!(
            "{DEEP}theorem t (x : Nat) : [{}] = [{}] := by simp\n",
            between(n, ", ", |i| format!("0 + x + {i}")),
            between(n, ", ", |i| format!("x + {i}"))
        )
    }),
    // (`split` has `simp` go through the whole goal, and code of Lean's decide each condition, with what `simp` made before it)
    ("conditions beside one another", 750, |n| {
        format!(
            "{DEEP}set_option warn.sorry false\ntheorem t (x : Nat) : [{}] = [] := by split <;> sorry\n",
            between(n, ", ", |i| format!("if x = {i} then {i} else x"))
        )
    }),
    ("hypotheses for omega", 60, |n| {
        let below = between(n, " ", |i| format!("(h{i} : a{i} < a{})", i + 1));
        format!(
            "theorem t ({} : Nat) {below} : a0 < a{n} := by omega\n",
            between(n + 1, " ", |i| format!("a{i}"))
        )
    }),
    ("omega", 200, |n| {
        each(n, |i| {
            format!(
                "example (a b c : Nat) (h : a + {i} < b) (g : b < c) : a + {i} < c := by omega\n"
            )
        })
    }),
    // (as many cases as the coefficient is big, each of which goes on with the list of those that were refuted)
    ("cases for grind", 16_000, |n| {
        format!(
            "{DEEP}example (x y : Int) : 6*x + {n}*y = 12 → 4*x - 2*y ≥ 1 → 5*x + 10*y ≤ 7 → x ≥ 0 → x ≤ 4 →\n    \
             8*x - 5*y ≥ -3 → False := by grind\n"
        )
    }),
    ("simp", 250, |n| {
        each(n, |i| {
            format!("example (a b : Nat) (h : a = {i}) : a + b = {i} + b := by simp [h]\n")
        })
    }),
    ("decide", 400, |n| {
        each(n, |i| format!("example : {i} % 7 < 7 := by decide\n"))
    }),
    ("errors", 1500, |n| {
        each(n, |i| format!("example : Nat := \"a{i}\"\n"))
    }),
    ("errors of the parser", 3000, |n| {
        each(n, |i| format!("def := {i}\n"))
    }),
    ("sorry", 1200, |n| {
        each(n, |i| format!("theorem t{i} : {i} = 1 := sorry\n"))
    }),
    ("warnings", 1200, |n| {
        each(n, |i| format!("def d{i} (x : Nat) : Nat := {i}\n"))
    }),
    ("questions", 1500, |n| {
        each(n, |i| format!("#check Nat.add {i}\n"))
    }),
    // (a program writes to an extension's state and reads it again and again, beside a few thousand modules)
    ("writes to a state", 20_000, |n| {
        format!(
            "import Lean\nopen Lean\nrun_cmd\n  let mut env ← getEnv\n  let mut all := 0\n  for i in [0:{n}] do\n    \
             env := aliasExtension.toEnvExtension.modifyState env fun s => {{ s with state := (s.state.1, s.state.2.insert (.num `n i) [`n]) }}\n    \
             env := aliasExtension.toEnvExtension.modifyState env id\n    \
             all := all + (aliasExtension.toEnvExtension.getState env).importedEntries.size\n  IO.println all\n"
        )
    }),
    // (each of them stands below all the variables and asks for none)
    ("questions below variables", 80_000, |n| {
        format!(
            "import Lean\nopen Lean Meta\nset_option maxHeartbeats 0\ndef f (n : Nat) : Nat := n + 1\nrun_meta\n  \
             let nat := mkConst ``Nat\n  let mut l : LocalContext := {{}}\n  \
             for i in [0:{n}] do l := l.mkLocalDecl ⟨.num `v i⟩ `x nat\n  for i in [0:{n} / 5] do\n    \
             withLCtx (l.mkLocalDecl ⟨.num `w i⟩ `y nat) #[] do\n      \
             discard <| whnf (mkApp (mkConst ``f) (mkRawNatLit i))\n"
        )
    }),
    ("evaluations", 200, |n| {
        each(n, |i| format!("#eval {i} + 1\n"))
    }),
    ("a loop", 1_000_000, |n| {
        format!(
            "def f (n : Nat) : Nat := Id.run do\n  let mut a := #[]\n  for i in [0:n] do a := a.push i\n  \
             return a.foldl (· + ·) 0\n#eval f {n}\n"
        )
    }),
];

/// The file with nothing in it: what `lean` takes for it, it takes for each kind of file.
const NOTHING: &str = "nothing.lean";

fn id(kind: &str, n: usize) -> String {
    format!("{}-{n}.lean", kind.replace(' ', "-"))
}

/// Where Lean's benchmarks are that are a file each. (Those of `tests/elab_bench` and `tests/compile_bench` are among its tests.)
const BENCHMARKS: [&str; 2] = ["tests/bench/sym", "tests/elab_bench"];

/// The file of a benchmark's imports alone, which is to it what [`NOTHING`] is to a kind of file.
fn imports_of(benchmark: &str) -> String {
    format!("{benchmark}: its imports")
}

/// The header of a Lean file, without its comments.
fn header(text: &str) -> String {
    let mut header = String::new();
    let mut comments = 0;
    for line in text.lines().map(str::trim) {
        let inside = comments > 0;
        comments += line.matches("/-").count();
        comments = comments.saturating_sub(line.matches("-/").count());
        if inside || line.is_empty() || line.starts_with("/-") || line.starts_with("--") {
            continue;
        }
        let first = line.split(' ').next().unwrap_or_default();
        if !["module", "prelude", "public", "meta", "import"].contains(&first) {
            break;
        }
        header.push_str(line);
        header.push('\n');
    }
    header
}

/// What a file took, the reference's side and slean's: billions of instructions where both sides' were counted, else seconds of
/// processor time, times three.
type Took = [f64; 2];

fn took(r: &ItemResult) -> Option<Took> {
    let sides = [r.reference_usage.as_ref()?, r.slean_usage.as_ref()?];
    let counted = |u: &Usage| u.instructions.map(|n| n as f64 / 1e9);
    match sides.map(counted) {
        [Some(a), Some(b)] => Some([a, b]),
        _ => Some(sides.map(|u| 3.0 * (u.user_s + u.sys_s))),
    }
}

/// Less than this says nothing: a third of a second.
const SHORT: f64 = 1.0;

/// How the time grew from the first file to the second, twice as large, where the second took long enough to say.
fn grew([one, two]: [f64; 2]) -> Option<f64> {
    (two > SHORT).then(|| two / one.max(two / 100.0))
}

/// What's to say of a file's time, and whether that's wrong.
type Says = (String, bool);

/// What's to say of a kind of file whose two sizes took `one` and `two` beyond a file with nothing in it, the second one `whole` with that: slean's time grew
/// faster than the size and than the reference's, or it's more than twice as long as that ([`long_time`]).
fn long_growth(one: Took, two: Took, whole: Took) -> Option<Says> {
    let [theirs, ours] = [0, 1].map(|side| grew([one[side], two[side]]));
    match ours {
        Some(ours) if ours > 2.7 && ours > 1.3 * theirs.unwrap_or(2.0) => {
            let theirs = theirs.unwrap_or(0.0);
            let says =
                format!("{ours:.1} times as long for twice the size, the reference {theirs:.1}");
            Some((says, true))
        }
        _ => long_time(two, whole),
    }
}

/// What's to say of a file that took `own` beyond its imports, and `whole` with them, where slean's time for the first is long and more than twice the
/// reference's. It's wrong where the second is, too: what an import leaves for later is done by the file that asks for it first, whose own part takes longer
/// then, and nobody waits longer for it.
fn long_time(own: Took, whole: Took) -> Option<Says> {
    let [beyond, with] = [own, whole].map(|[theirs, ours]| ours / theirs.max(0.01));
    let is_long = own[1] > 3.0 * SHORT && beyond > 2.0;
    let says = format!("{beyond:.1} times the reference's, {with:.1} with its imports");
    is_long.then_some((says, with > 2.0))
}

/// Whether a benchmark that isn't wrong nearly is: slean's time is over 1.6 times the reference's, beyond its imports and with them, and over half of what counts
/// as long. One at the limit is wrong by turns, at the second one by which machine it runs on, so a known file ([`KNOWN`]) is right again only once
/// it's further from both than that.
pub fn is_nearly_wrong(results: &[ItemResult], id: &str) -> bool {
    let of = |id: &str| results.iter().find(|r| r.id == id).and_then(took);
    let (Some(whole), Some(base)) = (of(id), of(&imports_of(id))) else {
        return false;
    };
    let own = [0, 1].map(|side| (whole[side] - base[side]).max(0.0));
    let nearly = |[theirs, ours]: Took| 1.25 * ours > 2.0 * theirs;
    2.0 * own[1] > 3.0 * SHORT && nearly(own) && nearly(whole)
}

/// What's wrong with a kind of file or a benchmark, and the files that say so.
pub struct Wrong {
    pub what: String,
    pub files: Vec<String>,
}

/// Files whose time is known to be wrong, each with what it took when that was written down and why.
pub type Known = [(&'static str, &'static str)];

/// Those there are: they don't make the check red, but another one that's wrong does, and so does one of these that isn't any more, until
/// its line goes (spec 040 FR121).
pub const KNOWN: &Known = &[
    (
        "tests/elab_bench/bv_epr_tptp_msc015-1-010.lean",
        "44.8 s, the reference's 18.9 (Dec 25, 2026): `bv_decide +epr` finds the instances of a quantifier; slean 1.12.0 40.2 s",
    ),
    (
        "writes-to-a-state-20000.lean",
        "3.9 s of processor time for the reference's 0.7 (Dec 31, 2026), and no step back: the first write to a state makes those of all extensions, on every thread. By the clock 0.54 s with 1.30.0, 1.23 with 1.29.0, 0.67 with official Lean; of processor time 3.9, 4.8 and 0.7 s",
    ),
    (
        "writes-to-a-state-40000.lean",
        "as the smaller one: what it takes is the first write's",
    ),
];

/// What `wrong` says once the files of `of` ([`KNOWN`]) are taken out: what's wrong besides them, and the known ones that were measured
/// and aren't wrong any more (`measured`: the ids that have a time).
pub fn besides_known(
    of: &Known,
    wrong: Vec<Wrong>,
    measured: &[&str],
) -> (Vec<Wrong>, Vec<&'static str>) {
    let known = |f: &String| of.iter().any(|(k, _)| k == f);
    let still: Vec<&str> = (wrong.iter())
        .flat_map(|w| w.files.iter())
        .filter(|f| known(f))
        .map(String::as_str)
        .collect();
    let right = (of.iter())
        .map(|&(k, _)| k)
        .filter(|k| measured.contains(k) && !still.contains(k))
        .collect();
    let others = wrong
        .into_iter()
        .filter(|w| !w.files.iter().all(known))
        .collect();
    (others, right)
}

/// How many times more than once a file is measured, by itself, as long as it's one of [`to_measure_again`].
pub const AGAIN: usize = 4;

/// The files of `results` to be measured again, by themselves: those that look wrong and aren't in `of` ([`KNOWN`]), and those in it that
/// don't look wrong any more. (What else ran beside a file's imports alone makes them take longer, and what the file takes beyond them less. And a
/// known one that's as slow as before has nothing to tell: two of them take minutes.)
pub fn to_measure_again(of: &Known, results: &[ItemResult]) -> Vec<String> {
    let wrong: Vec<String> = (verdict(results).1.into_iter())
        .flat_map(|w| w.files)
        .collect();
    let known = |f: &str| of.iter().any(|(known, _)| *known == f);
    let looks_right = |f: &str| {
        let there = results.iter().any(|r| r.id == f);
        there && !wrong.iter().any(|w| w == f) && !is_nearly_wrong(results, f)
    };
    let right = of.iter().map(|&(f, _)| f).filter(|f| looks_right(f));
    let others = wrong.iter().filter(|f| !known(f)).cloned();
    others.chain(right.map(String::from)).collect()
}

/// What `results` say: a line for each kind of file and each benchmark that takes long, and what's wrong.
pub fn verdict(results: &[ItemResult]) -> (Vec<String>, Vec<Wrong>) {
    let of = |id: &str| results.iter().find(|r| r.id == id).and_then(took);
    let beyond = |id: &str, base: &str| {
        let base = of(base).unwrap_or_default();
        of(id).map(|t| [0, 1].map(|side| (t[side] - base[side]).max(0.0)))
    };
    let (mut lines, mut wrong) = (vec![], vec![]);
    let mut say = |name: &str, took: String, says: Option<Says>, files: Vec<String>| {
        let mark = says.as_ref().map(|(why, is_wrong)| match is_wrong {
            true => format!("  WRONG: {why}"),
            false => format!("  {why}"),
        });
        lines.push(format!("{name:<44} {took}{}", mark.unwrap_or_default()));
        let is_wrong = says.filter(|(_, is_wrong)| *is_wrong);
        wrong.extend(is_wrong.map(|(why, _)| Wrong {
            what: format!("{name}: {why}"),
            files,
        }));
    };
    for (kind, n, _) in KINDS {
        let files = [*n, 2 * n].map(|n| id(kind, n));
        if let (Some(one), Some(two)) = (beyond(&files[0], NOTHING), beyond(&files[1], NOTHING)) {
            let side = |i: usize| {
                let times = grew([one[i], two[i]]).map_or("    -".into(), |g| format!("{g:5.1}"));
                format!("{:7.1} {:7.1} {times}", one[i], two[i])
            };
            let whole = of(&files[1]).unwrap_or(two);
            let took = format!("{} | {}", side(0), side(1));
            say(kind, took, long_growth(one, two, whole), files.to_vec());
        }
    }
    for r in results.iter().filter(|r| r.id.ends_with(".lean")) {
        if !r.id.starts_with("tests/") {
            continue;
        }
        if let (Some(own), Some(whole)) = (beyond(&r.id, &imports_of(&r.id)), took(r))
            && own[1] > 3.0 * SHORT
        {
            // (beyond its imports, and with them)
            let side = |i: usize| format!("{:7.1} of {:5.1}      ", own[i], whole[i]);
            let took = format!("{}| {}", side(0), side(1));
            say(&r.id, took, long_time(own, whole), vec![r.id.clone()]);
        }
    }
    (lines, wrong)
}

/// Whether what a run took says something of the file: its instructions do, whatever else the machine did; its processor time only
/// where that wasn't much (spec 004 FR7).
fn is_measured(u: &Usage) -> bool {
    u.instructions.is_some() || busy_beside(u.others).is_none()
}

/// What `results` are asked of: each kind of file and each benchmark, with the files that its answer goes by.
fn asked(results: &[ItemResult]) -> Vec<(String, Vec<String>)> {
    let there = |id: &String| results.iter().any(|r| r.id == *id);
    let kinds = KINDS.iter().map(|(kind, n, _)| {
        let files = [id(kind, *n), id(kind, 2 * n), NOTHING.to_string()];
        (kind.to_string(), files.to_vec())
    });
    let is_benchmark = |id: &&String| id.starts_with("tests/") && id.ends_with(".lean");
    let benchmarks = results.iter().map(|r| &r.id).filter(is_benchmark);
    let benchmarks = benchmarks.map(|id| (id.clone(), vec![id.clone(), imports_of(id)]));
    let kinds = kinds.filter(|(_, files)| files[..2].iter().any(there));
    kinds.chain(benchmarks).collect()
}

/// The kinds and the benchmarks of `results` that have no answer: one of their files has no time on one of the sides, most of all since a
/// limit ended it.
pub fn unanswered(results: &[ItemResult]) -> Vec<String> {
    let timed = |id: &String| {
        let result = results.iter().find(|r| r.id == *id);
        result.and_then(took).is_some()
    };
    let mut asked = asked(results);
    asked.retain(|(_, files)| !files.iter().all(timed));
    asked.into_iter().map(|(what, _)| what).collect()
}

/// How many kinds and benchmarks `results` answer, and how many of the answers go by a time that something else on the machine ran beside:
/// it may have made the reference as slow as slean is.
pub fn answers_beside_others(results: &[ItemResult]) -> (usize, usize) {
    let (asked, busy) = (asked(results), not_measured(results));
    let beside = |(_, files): &&(String, Vec<String>)| files.iter().any(|f| busy.contains(f));
    (asked.len(), asked.iter().filter(beside).count())
}

/// The files of `results` that something else on the machine kept from being measured, on either side.
pub fn not_measured(results: &[ItemResult]) -> Vec<String> {
    let sides = |r: &ItemResult| [r.reference_usage, r.slean_usage];
    let not = |r: &&ItemResult| sides(r).iter().flatten().any(|u| !is_measured(u));
    results.iter().filter(not).map(|r| r.id.clone()).collect()
}

/// Takes what `again` measured of the same files into `results`: what is a measurement for what isn't, and else what is less, since
/// whatever else runs on a machine makes a file slower and never faster.
pub fn least(results: &mut [ItemResult], again: Vec<ItemResult>) {
    let less = |a: &mut Option<Usage>, b: Option<Usage>| {
        let at = |u: &Usage| (!is_measured(u), u.instructions, u.user_s + u.sys_s);
        if let (Some(a), Some(b)) = (a, b)
            && at(&b) < at(a)
        {
            *a = b;
        }
    };
    for new in again {
        if let Some(old) = results.iter_mut().find(|r| r.id == new.id) {
            less(&mut old.reference_usage, new.reference_usage);
            less(&mut old.slean_usage, new.slean_usage);
        }
    }
}

pub struct Growth;

impl Corpus for Growth {
    fn name(&self) -> &'static str {
        "growth"
    }

    fn description(&self) -> &'static str {
        "each kind of file at two sizes, and Lean's own benchmarks: whether slean's time grows as the reference's does"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let at = ctx.work.join("src").join("growth");
        std::fs::create_dir_all(&at).map_err(|e| format!("{}: {e}", at.display()))?;
        let mut files = vec![(NOTHING.to_string(), "def x := 1\n".to_string())];
        for (kind, n, text) in KINDS {
            files.extend([*n, 2 * n].map(|n| (id(kind, n), text(n))));
        }
        let mut items = Vec::new();
        // Written only when it changes: another run may be reading it.
        let write = |name: &str, text: &str| -> Result<PathBuf, String> {
            let file = at.join(name);
            if std::fs::read_to_string(&file).ok().as_deref() != Some(text) {
                std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))?;
            }
            Ok(file)
        };
        for (id, text) in files {
            let file = write(&id, &text)?;
            // (the empty file is what all the others are compared with)
            if id == NOTHING || opts.selects(&id) {
                items.push(item(id, file, OutputMode::Exact));
            }
        }
        let lean = super::lean_tests::checkout(ctx)?;
        for dir in BENCHMARKS {
            let dir = lean.join(dir);
            let there = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let there = there.flatten().map(|f| f.path());
            for file in there.filter(|f| f.extension().is_some_and(|e| e == "lean")) {
                let id = file
                    .strip_prefix(&lean)
                    .unwrap_or(&file)
                    .to_string_lossy()
                    .into_owned();
                if opts.selects(&id) {
                    let text = std::fs::read_to_string(&file)
                        .map_err(|e| format!("{}: {e}", file.display()))?;
                    let name = format!("imports-of-{}", id.replace('/', "-"));
                    let imports = write(&name, &header(&text))?;
                    items.push(item(imports_of(&id), imports, OutputMode::Exit));
                    // (many say how long they took)
                    items.push(item(id, file, OutputMode::Exit));
                }
            }
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{} kinds of files at two sizes each, and Lean's benchmarks",
                KINDS.len()
            )],
        })
    }
}

fn item(id: String, file: PathBuf, output: OutputMode) -> Item {
    let dir = file.parent().unwrap_or(Path::new("/")).to_path_buf();
    let name = file
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    Item {
        id,
        task: Task::Cmd(CmdTask {
            dir,
            copy: false,
            lean_path: vec![],
            setup: vec![],
            step: Step {
                program: Program::Tool(Tool::Lean),
                // (on one thread: how much longer an import takes on several differs from run to run by more than a file's time)
                args: vec!["-j1".into(), name],
            },
            expect: vec![],
            output,
            inputs: vec![file],
            timeout: Duration::from_secs(900),
        }),
        cost: 10.0,
        serial: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::{Mode, Status};

    /// spec 040 FR121: a file twice as large may take about twice as long, or as much longer as the reference does; not more, and
    /// not over twice the reference's time. What's too short says nothing.
    #[test]
    fn what_grows_faster_than_its_size_is_wrong() {
        let is_wrong = |says: Option<Says>| says.is_some_and(|(_, is_wrong)| is_wrong);
        let wrong = |one, two| is_wrong(long_growth(one, two, two));
        assert!(!wrong([10.0, 5.0], [20.0, 11.0]));
        // the strings of Dec 24
        assert!(wrong([4.0, 5.0], [8.0, 20.0]));
        // a square in both
        assert!(!wrong([10.0, 5.0], [40.0, 21.0]));
        assert!(wrong([10.0, 2.0], [30.0, 16.0]));
        // too short, and a first file that took nothing
        assert!(!wrong([0.0, 0.0], [0.1, 0.9]));
        assert!(wrong([0.0, 0.0], [1.0, 1.9]));
        let wrong_time = |own| is_wrong(long_time(own, own));
        assert!(wrong_time([1.0, 4.0]));
        assert!(!wrong_time([1.0, 2.5]) && !wrong_time([10.0, 19.0]));
    }

    /// spec 040 FR121: where an import leaves some of its work for whoever asks first, a file takes longer beyond its imports, and nobody waits longer. (`import Lean`
    /// took 1.15 s until Dec 29, 2026, and 0.67 s from then on; Lean's `big_deceq_rec.lean` 0.67 s beyond that, and then 1.06 s: together less than before. The
    /// check called it wrong.) Such a file is right, and its line says both; one that takes more than twice as long as a whole is wrong.
    #[test]
    fn a_file_whose_import_got_shorter_is_right() {
        // (in seconds times three, as `took` has them)
        let times = |own: [f64; 2], imports: [f64; 2]| {
            let whole = [0, 1].map(|i| own[i] + imports[i]);
            long_time(own.map(|s| 3.0 * s), whole.map(|s| 3.0 * s))
        };
        let (before, now) = ([0.64, 1.15], [0.64, 0.67]);
        assert_eq!(times([0.52, 0.67], before), None);
        let says = "2.0 times the reference's, 1.5 with its imports";
        assert_eq!(times([0.52, 1.06], now), Some((says.to_owned(), false)));
        let says = "3.8 times the reference's, 2.3 with its imports";
        assert_eq!(times([0.52, 2.0], now), Some((says.to_owned(), true)));
    }

    /// spec 040 FR121: a benchmark is compared by what it takes beyond its imports, a kind of file beyond one with nothing in it,
    /// and a second measurement only ever takes time away.
    #[test]
    fn a_file_is_measured_beyond_its_imports() {
        let result = |id: &str, theirs: f64, ours: f64| {
            let usage = |s: f64| {
                Some(Usage {
                    user_s: s / 3.0,
                    ..Usage::wall(Duration::ZERO)
                })
            };
            ItemResult {
                id: id.into(),
                mode: Mode::Elab,
                status: Status::Pass,
                detail: String::new(),
                decline_reason: None,
                explained: None,
                other_proofs: vec![],
                reference_varies: None,
                limits_apart: vec![],
                known_apart: vec![],
                wrong_questions: vec![],
                reference_ok: None,
                reference_detail: String::new(),
                reference_verdict: None,
                reference_usage: usage(theirs),
                slean_usage: usage(ours),
            }
        };
        let (kind, n, _) = KINDS[0];
        let mut results = vec![
            result(NOTHING, 1.0, 1.0),
            result(&id(kind, n), 11.0, 6.0),
            result(&id(kind, 2 * n), 21.0, 31.0),
            result("tests/a.lean", 5.0, 14.0),
            result(&imports_of("tests/a.lean"), 1.0, 7.0),
            result("tests/b.lean", 5.0, 14.0),
            // (beyond its imports alone)
            result("tests/d.lean", 11.0, 14.0),
            result(&imports_of("tests/d.lean"), 10.0, 10.0),
        ];
        let what = |results: &[ItemResult]| -> Vec<Vec<String>> {
            verdict(results).1.into_iter().map(|w| w.files).collect()
        };
        let strings = vec![id(kind, n), id(kind, 2 * n)];
        assert_eq!(what(&results), [strings, vec!["tests/b.lean".into()]]);
        let again = vec![
            result(&id(kind, 2 * n), 30.0, 11.0),
            result("tests/b.lean", 9.0, 15.0),
        ];
        least(&mut results, again);
        assert_eq!(what(&results), [["tests/b.lean".to_string()]]);
        let lines = verdict(&results).0;
        assert_eq!(lines.len(), 4);
        let its = lines.iter().find(|l| l.starts_with("tests/d.lean"));
        let its: Vec<&str> = its.expect("its line").split_whitespace().collect();
        let says = "tests/d.lean 1.0 of 11.0 | 4.0 of 14.0 4.0 times the reference's, 1.3 with its imports";
        assert_eq!(its.join(" "), says);
        // (a known one is right again only where it's well under the limit)
        let nearly_of = |theirs: f64, ours: f64| {
            let of = [
                result("tests/c.lean", theirs, ours),
                result(&imports_of("tests/c.lean"), 0.0, 0.0),
            ];
            (what(&of).len(), is_nearly_wrong(&of, "tests/c.lean"))
        };
        let nearly = |ours: f64| nearly_of(10.0, ours);
        assert_eq!(nearly(20.1), (1, true));
        assert_eq!(nearly(19.9), (0, true));
        assert_eq!(nearly(15.9), (0, false));
        // (four times the reference's, over and under half of what counts as long)
        assert_eq!(nearly_of(0.4, 1.6), (0, true));
        assert_eq!(nearly_of(0.35, 1.4), (0, false));
        assert!(!is_nearly_wrong(&[], "tests/c.lean"));
        // (four times beyond its imports, and 1.3 times with them)
        assert!(!is_nearly_wrong(&results, "tests/d.lean"));
        assert_eq!(
            header(
                "/- a\nimport no -/\nmodule -- x\n\npublic import A.B\nimport C\n\n/-- d -/\ndef x := 1\nimport D\n"
            ),
            "module -- x\npublic import A.B\nimport C\n"
        );
    }

    /// spec 040 FR121, spec 004 FR7: a time that something else on the machine ran beside is given up for one that nothing did,
    /// though that's longer, and never the other way round; counted instructions are a measurement whatever ran beside them.
    #[test]
    fn a_time_beside_other_work_is_given_up() {
        let usage = |s: f64, busy: f64, instructions| Usage {
            user_s: s,
            others: Some(crate::machine::Others { busy, of: 176 }),
            instructions,
            ..Usage::wall(Duration::ZERO)
        };
        let result = |u: Usage| ItemResult {
            id: "a".into(),
            mode: Mode::Elab,
            status: Status::Pass,
            detail: String::new(),
            decline_reason: None,
            explained: None,
            other_proofs: vec![],
            reference_varies: None,
            limits_apart: vec![],
            known_apart: vec![],
            wrong_questions: vec![],
            reference_ok: None,
            reference_detail: String::new(),
            reference_verdict: None,
            reference_usage: Some(usage(1.0, 0.0, None)),
            slean_usage: Some(u),
        };
        let much = 170.0;
        let mut results = vec![result(usage(2.0, much, None))];
        assert_eq!(not_measured(&results), ["a"]);
        least(&mut results, vec![result(usage(3.0, 0.1, None))]);
        assert!(not_measured(&results).is_empty());
        least(&mut results, vec![result(usage(1.0, much, None))]);
        assert_eq!(results[0].slean_usage.unwrap().user_s, 3.0);
        assert!(not_measured(&[result(usage(2.0, much, Some(7)))]).is_empty());
    }

    /// spec 040 FR121: a kind or a benchmark that has a file without a time is named, and one of which no file was asked for isn't; and
    /// an answer that goes by a time beside other work is counted, the reference's side as well.
    #[test]
    fn what_has_no_answer_is_named() {
        let usage = |busy: f64| Usage {
            user_s: 1.0,
            others: Some(crate::machine::Others { busy, of: 176 }),
            ..Usage::wall(Duration::ZERO)
        };
        let result = |id: &str, reference_usage, slean_usage| ItemResult {
            reference_usage,
            slean_usage,
            ..ItemResult::new(id, Mode::Elab)
        };
        let quiet = Some(usage(0.0));
        let (kind, n, _) = KINDS[0];
        let mut results = vec![
            result(NOTHING, quiet, quiet),
            result(&id(kind, n), quiet, quiet),
            result(&id(kind, 2 * n), quiet, quiet),
            result("tests/a.lean", quiet, quiet),
            result(&imports_of("tests/a.lean"), quiet, quiet),
        ];
        assert!(unanswered(&results).is_empty());
        assert_eq!(answers_beside_others(&results), (2, 0));
        results[2].reference_usage = Some(usage(170.0));
        assert_eq!(answers_beside_others(&results), (2, 1));
        results[2].reference_usage = None;
        assert_eq!(unanswered(&results), [kind]);
        results.pop();
        assert_eq!(unanswered(&results), [kind, "tests/a.lean"]);
    }

    /// spec 040 FR121: what's measured again is what looks wrong and isn't known to be, and a known file that looks right; not one that's as
    /// slow as it's known to be, or nearly. (Dec 25: a file was "right now" since other work ran beside its imports' run, which was never
    /// repeated.)
    #[test]
    fn a_known_file_that_looks_right_is_measured_again() {
        let usage = |s: f64| {
            Some(Usage {
                user_s: s / 3.0,
                ..Usage::wall(Duration::ZERO)
            })
        };
        let result = |id: &str, theirs: f64, ours: f64| ItemResult {
            reference_usage: usage(theirs),
            slean_usage: usage(ours),
            ..ItemResult::new(id, Mode::Elab)
        };
        let list: &Known = &[("tests/known.lean", "since a day")];
        let (known, _) = list[0];
        let again = |id: &str, ours: f64, imports: f64| {
            let results = [
                result(id, 5.0, ours),
                result(&imports_of(id), 1.0, imports),
                result("tests/b.lean", 5.0, 5.0),
                result(&imports_of("tests/b.lean"), 1.0, 1.0),
            ];
            to_measure_again(list, &results)
        };
        let none = Vec::<String>::new();
        // (four beyond its imports are the reference's, 13 are wrong, 7.5 nearly, 2 right)
        assert_eq!(again(known, 14.0, 1.0), none);
        assert_eq!(again(known, 8.5, 1.0), none);
        assert_eq!(again(known, 14.0, 12.0), [known]);
        assert_eq!(again("tests/a.lean", 14.0, 1.0), ["tests/a.lean"]);
        assert_eq!(again("tests/a.lean", 14.0, 12.0), none);
        // (one that wasn't asked for isn't measured, either)
        let other = [result("tests/b.lean", 5.0, 5.0)];
        assert_eq!(to_measure_again(list, &other), none);
    }

    /// spec 040 FR121: a file that is known to be wrong doesn't make the check red, another one beside it does, and so does the known one
    /// once it's right, until its line goes; one that wasn't measured says nothing.
    #[test]
    fn a_known_file_is_wrong_alone() {
        let list: &Known = &[("tests/known.lean", "since a day")];
        let (known, _) = list[0];
        let wrong = |files: &[&str]| Wrong {
            what: files.join(", "),
            files: files.iter().map(|f| f.to_string()).collect(),
        };
        let (others, right) = besides_known(list, vec![wrong(&[known])], &[known]);
        assert!(others.is_empty() && right.is_empty());
        let (others, right) = besides_known(
            list,
            vec![wrong(&[known]), wrong(&["tests/b.lean"])],
            &[known],
        );
        assert_eq!((others.len(), right.len()), (1, 0));
        let (others, right) = besides_known(list, vec![], &[known]);
        assert_eq!((others.len(), right), (0, vec![known]));
        let (others, right) = besides_known(list, vec![], &[]);
        assert!(others.is_empty() && right.is_empty());
        for (file, why) in KNOWN {
            assert!(file.ends_with(".lean") && !why.is_empty());
        }
    }

    /// spec 040 FR121: every kind has a file at each size, of its own name, and the second is twice the first, or more.
    #[test]
    fn a_kind_s_second_file_is_twice_the_first() {
        let mut names = std::collections::BTreeSet::new();
        for (kind, n, text) in KINDS {
            let (one, two) = (text(*n), text(2 * n));
            assert!(
                names.insert(id(kind, *n)) && names.insert(id(kind, 2 * n)),
                "{kind}"
            );
            // (these say how often in a number)
            let twice = two.len() * 10 >= one.len() * 18 && two.len() * 10 <= one.len() * 26;
            let says_how_often = [
                "a loop",
                "cases for grind",
                "questions below variables",
                "writes to a state",
            ];
            assert!(
                twice || says_how_often.contains(kind),
                "{kind}: {} and {}",
                one.len(),
                two.len()
            );
        }
    }
}
