//! `goal-fuzz` (spec 027 FR72): random goals, each for one of Lean's tactics: `grind` with all its solvers, `simp`, `omega`, `cutsat`,
//! `bv_decide` and others. What Lean says of a goal, and each constant that its proof leaves, is a line, and each line has to be the
//! reference's. A goal begins with the state that the one before it began with, so one that's red is red by itself, unless what slean keeps
//! from goal to goal is at fault.

use super::{Corpus, Options, Prepared};
use crate::corpus::{CmdTask, Ctx, Item, OutputMode, Program, Step, Task, Tool};
use slean_base::random::Random;
use std::time::Duration;

/// What the goals are about, and the command that asks one: `goal N theorem T …`.
const ABOUT: &str = include_str!("../../data/goals.lean");

/// How many files, and how many goals each.
const FILES: usize = 160;
const EACH: usize = 25;

/// The seed when none is given (`--seed`; each full check gives a new one, spec 004 FR82).
const SEED: u64 = 0x5eed_0e1a_b0c4_2026;

/// The terms of a kind: what they are at their smallest, and what they're made of. `{int}` is a term of the kind `int` that's one smaller,
/// `{int.}` one of its smallest. (What stands there twice comes twice as often.)
type Kind = (
    &'static str,
    &'static [&'static str],
    &'static [&'static str],
);

/// `A0`, `A1`, `A2` and `SZ` are functions whose instance has a universe that nothing else fixes.
const KINDS: &[Kind] = &[
    (
        "k",
        &["2", "3", "-1", "-2", "5", "-7", "13", "-40", "211"],
        &[],
    ),
    ("c", &["0", "1", "-1", "2", "3", "-3", "7", "10", "64"], &[]),
    (
        "nat",
        &[
            "a", "a", "b", "b", "c", "n", "m", "x.length", "s.k", "(f a)", "p.1", "0", "1", "2",
            "3", "5", "10", "64", "(A0 a)", "(A0 b)", "(A2 a b)", "(SZ i)",
        ],
        &[
            "({nat} + {nat})",
            "({nat} + {nat})",
            "({nat} - {nat})",
            "({nat} - {nat})",
            "({nat} * {nat})",
            "(2 * {nat})",
            "({nat} % 3)",
            "({nat} / 2)",
            "(f {nat})",
            "(if {nat} ≤ {nat} then {nat.} else {nat.})",
            "(max {nat} {nat})",
            "(min {nat} {nat})",
            "({list}).length",
            "({nat}).succ",
            "(match {nat.} with | 0 => {nat.} | k + 1 => k)",
            "(({list}).foldr (· + ·) {nat})",
            "(shift {nat} {nat})",
            "(A1 {nat})",
            "(G {nfun})",
            "({fin}).val",
            "({byte}).toNat",
        ],
    ),
    (
        "int",
        &[
            "i",
            "i",
            "j",
            "j",
            "k",
            "(a : Int)",
            "(b : Int)",
            "(-3 : Int)",
            "(-1 : Int)",
            "(0 : Int)",
            "(1 : Int)",
            "(2 : Int)",
            "(7 : Int)",
            "(A0 i)",
            "(A0 j)",
            "(A0 k)",
            "(A2 i k)",
            "(SZ j : Int)",
        ],
        &[
            "({int} + {int})",
            "({int} + {int})",
            "({int} - {int})",
            "({int} - {int})",
            "({int} * {int})",
            "(3 * {int})",
            "(-{int})",
            "({int} % 4)",
            "({int} / 3)",
            "(A1 {int})",
            "(if {int} ≤ {int} then {int.} else {int.})",
            "(match {int.} with | 0 => {int.} | 1 => {int.} | _ => {int.})",
            "(gi {int})",
        ],
    ),
    (
        "list",
        &["x", "x", "y", "y", "z", "([] : List Nat)", "[a]", "[a, b]"],
        &[
            "({list} ++ {list})",
            "({list} ++ {list})",
            "({nat.} :: {list})",
            "({list}).reverse",
            "(({list}).map f)",
            "(({list}).map (fun k => k + {nat.}))",
            "(({list}).filter (· < {nat.}))",
            "(({list}).take {nat.})",
            "(({list}).drop {nat.})",
            "(if {nat.} ≤ {nat.} then {list} else {list})",
            "(List.replicate 2 {nat.})",
        ],
    ),
    (
        "bool",
        &["u", "v", "w", "true", "false"],
        &[
            "({bool} && {bool})",
            "({bool} || {bool})",
            "(!{bool})",
            "({bool} ^^ {bool})",
            "(decide ({nat.} ≤ {nat.}))",
            "({nat.} == {nat.})",
        ],
    ),
    (
        "bits",
        &["s1", "s1", "s2", "s2", "3#8", "0#8", "255#8"],
        &[
            "({bits} + {bits})",
            "({bits} - {bits})",
            "({bits} * {bits})",
            "({bits} &&& {bits})",
            "({bits} ||| {bits})",
            "({bits} ^^^ {bits})",
            "(~~~{bits})",
            "({bits} <<< 3)",
            "({bits} >>> 4)",
        ],
    ),
    (
        "fin",
        &["n1", "n1", "n2", "n2", "(0 : Fin 5)", "(3 : Fin 5)"],
        &[
            "({fin} + {fin})",
            "({fin} - {fin})",
            "({fin} * {fin})",
            "(Fin.ofNat 5 {nat.})",
            "(if {fin} ≤ {fin} then {fin.} else {fin.})",
        ],
    ),
    (
        "byte",
        &["b1", "b1", "b2", "b2", "(7 : UInt8)", "(200 : UInt8)"],
        &[
            "({byte} + {byte})",
            "({byte} - {byte})",
            "({byte} * {byte})",
            "({byte} / 3)",
            "({byte} % 16)",
            "({byte} &&& 15)",
            "({nat.}).toUInt8",
        ],
    ),
    (
        "option",
        &[
            "o",
            "(none : Option Nat)",
            "(some a)",
            "(some b)",
            "x.head?",
            "x[a]?",
        ],
        &[
            "(({option}).map f)",
            "(({option}).filter (· < {nat.}))",
            "({option} <|> {option.})",
            "(some (({option}).getD {nat.}))",
            "(({option}).bind fun k => if k < {nat.} then some (k + 1) else none)",
        ],
    ),
    // a field, a ring, a type with an order and one with an operation, and one whose ring and order come by the class with the universe
    (
        "field",
        &[
            "d1", "d2", "d3", "(A0 d1)", "(A0 d2)", "(A0 d3)", "(0 : α)", "(1 : α)", "(2 : α)",
        ],
        &[
            "({field} + {field})",
            "({field} - {field})",
            "({field} * {field})",
            "(-{field})",
            "({field} / 2)",
            "(A0 {field})",
            "{field.}⁻¹",
        ],
    ),
    (
        "ring",
        &[
            "r1", "r2", "r3", "(A0 r1)", "(A0 r2)", "(A0 r3)", "(0 : β)", "(1 : β)", "(3 : β)",
        ],
        &[
            "({ring} + {ring})",
            "({ring} - {ring})",
            "({ring} * {ring})",
            "(-{ring})",
            "({ring.} ^ 2)",
            "(A0 {ring})",
        ],
    ),
    (
        "order",
        &["o1", "o2", "o3", "(A0 o1)", "(A0 o2)", "(A0 o3)"],
        &["(A0 {order})", "(A0 (A0 {order}))"],
    ),
    (
        "ordered",
        &[
            "w1", "w2", "w3", "(A0 w1)", "(A0 w2)", "(0 : ε)", "(1 : ε)", "(2 : ε)",
        ],
        &[
            "({ordered} + {ordered})",
            "({ordered} - {ordered})",
            "({ordered} * {ordered})",
            "(-{ordered})",
            "(A0 {ordered})",
        ],
    ),
    (
        "word",
        &["e1", "e2", "e3", "(Op.e.{0} : δ)", "(A0 e1)", "(A0 e2)"],
        &[
            "({word} ⋆ {word})",
            "({word} ⋆ {word})",
            "({word} ⋆ {word})",
            "(Op.inv.{0} {word})",
        ],
    ),
    // sets of numbers, and functions between them
    (
        "set",
        &[
            "q",
            "q",
            "r",
            "(fun k => q k)",
            "(fun _ => True)",
            "(fun k => k < a)",
            "(fun k => b < k)",
            "(fun k => k = a)",
        ],
        &[
            "(fun k => k < {nat.})",
            "(fun k => q k ∧ k ≠ {nat.})",
            "(fun k => q (g k) ∨ {set.} k)",
            "(fun k => r k → {set.} k)",
            "(fun k => ∃ l, k < l ∧ l < {nat.})",
            "(fun k => g k = k)",
            "(fun k => g (k + {nat.}) = g k)",
            "(fun k => ¬ {set.} k)",
        ],
    ),
    (
        "nfun",
        &["g", "g", "f", "(fun k => k)", "(fun k => k + a)"],
        &[
            "(fun k => g k + {nat.})",
            "(fun k => g (g k))",
            "(fun _ => {nat.})",
            "(fun k => if k < {nat.} then k else {nat.})",
        ],
    ),
    // what a goal is about: propositions
    (
        "of-all",
        &[],
        &[
            "{nat} = {nat}",
            "{nat} = {nat}",
            "{nat} ≤ {nat}",
            "{nat} ≤ {nat}",
            "{nat} < {nat}",
            "{nat.} ≠ {nat}",
            "{list} = {list}",
            "{list} = {list}",
            "{nat.} ∈ {list}",
            "{bool} = {bool}",
            "{bool} = true",
            "{int} = {int}",
            "{int} ≤ {int}",
            "{int} < {int}",
            "{bits} = {bits}",
            "{fin} = {fin}",
            "{fin} ≤ {fin}",
            "{byte} = {byte}",
            "{byte} < {byte}",
            "{option} = {option}",
            "{word} = {word}",
            "P",
            "Q",
            "P ∧ Q",
            "q {nat.}",
            "Ev {nat.}",
            "R {nat.} {nat.}",
            "s = { k := {nat.}, b := {bool.} }",
            "p = ({nat.}, {nat.})",
            "(∀ k, q k → q (k + 1))",
            "(∃ k, q k ∧ k ≤ {nat.})",
        ],
    ),
    (
        "of-ints",
        &[],
        &[
            "{int} = {int}",
            "{int} ≤ {int}",
            "{int} ≤ {int}",
            "{int} < {int}",
            "{int} ≠ {int}",
            "2 ∣ {int}",
            "3 ∣ {int}",
            "pr {int.}",
            "gi {int.} = {int.}",
            "(∀ k, pr k → pr (A0 k + 1))",
            "(∀ k, gi (A0 k) = k)",
            "(∃ k, pr k ∧ k ≤ {int.})",
            // (alike but for the universe of an instance)
            "pr (A0 i)",
            "pr (A1 i)",
        ],
    ),
    (
        "of-nats",
        &[],
        &[
            "{nat} = {nat}",
            "{nat} ≤ {nat}",
            "{nat} ≤ {nat}",
            "{nat} < {nat}",
            "{nat} ≠ {nat}",
            "2 ∣ {nat}",
            "({nat} : Int) ≤ {int.}",
        ],
    ),
    // terms whose type goes by another term: equations between them can only be `HEq`s
    (
        "of-types-by-terms",
        &[],
        &[
            "a = b",
            "n = a",
            "x = y",
            "V a ≍ V b",
            "(∃ h : a = b, h ▸ V a = V b)",
            "(∃ h : b = a, W a (h ▸ V b) = {nat.})",
            "W a (V a) = {nat.}",
            "W b (V b) = {nat}",
            "W n (V n) ≤ {nat.}",
            "(∃ h : a < x.length, x[a]'h = {nat.})",
            "(∀ h : b < y.length, y[b]'h = {nat.})",
            "(∀ h : a < x.length, x[a]'h < {nat.})",
            "a < x.length",
            "b < y.length",
        ],
    ),
    (
        "of-a-field",
        &[],
        &[
            "{field} = {field}",
            "{field} ≤ {field}",
            "{field} < {field}",
            "{field} ≠ {field}",
        ],
    ),
    (
        "of-a-ring",
        &[],
        &["{ring} = {ring}", "{ring} = {ring}", "{ring} ≠ {ring}"],
    ),
    (
        "of-an-order",
        &[],
        &[
            "{order} ≤ {order}",
            "{order} ≤ {order}",
            "{order} < {order}",
            "{order} = {order}",
        ],
    ),
    (
        "of-an-ordered-ring",
        &[],
        &[
            "{ordered} = {ordered}",
            "{ordered} ≤ {ordered}",
            "{ordered} < {ordered}",
            "{ordered} ≠ {ordered}",
        ],
    ),
    (
        "of-words",
        &[],
        &["{word} = {word}", "{word} = {word}", "{word} ≠ {word}"],
    ),
    (
        "of-sets",
        &[],
        &[
            "PP {set}",
            "PP {set}",
            "{set} = {set}",
            "{set} = {set}",
            "(PP {set} ↔ PP {set})",
            "G {nfun} = {nat.}",
            "{nfun} = {nfun}",
            "q {nat.}",
            "QQ {set} {nat.}",
            "g {nat.} = {nat.}",
        ],
    ),
];

/// What makes one proposition of others.
const TOGETHER: &[&str] = &[
    "(@ ∧ @)",
    "(@ ∧ @)",
    "(@ ∨ @)",
    "(@ ∨ @)",
    "(@ → @)",
    "(@ → @)",
    "¬(@)",
    "(@ ↔ @)",
];

/// `{h}` is one of the hypotheses' names.
const GRIND: &[&str] = &[
    "grind",
    "grind",
    "grind",
    "grind",
    "grind",
    "grind (splits := 2)",
    "grind (gen := 2)",
    "grind -ring",
    "grind -linarith",
    "grind -funext",
    "grind -funCC",
    "grind only",
    "grind only [f_def]",
    "(simp only []; grind)",
    "(have := {h}; grind)",
];
const INTEGERS: &[&str] = &[
    "grind",
    "grind",
    "grind",
    "lia",
    "cutsat",
    "omega",
    "omega",
    "grind -linarith",
    "grind -ring",
    "simp_all",
];
const ALL: &[&str] = &[
    "grind",
    "grind",
    "grind",
    "grind",
    "grind [f_def]",
    "grind [f_mono]",
    "grind [q_all]",
    "grind (splits := 3) (ematch := 2)",
    "simp",
    "simp",
    "simp [{h}]",
    "simp [f_def, {h}]",
    "simp [List.length_append, {h}]",
    "simp only [Nat.add_comm]",
    "simp only [← f_def]",
    "simp at {h}",
    "simp +arith",
    "simp +contextual",
    "simp_all",
    "simp_all",
    "simp_all",
    "omega",
    "omega",
    "omega",
    "decide",
    "(cases o <;> simp_all)",
    "(cases x <;> simp_all)",
    "(cases u <;> cases v <;> simp_all)",
    "(cases {h} <;> simp_all)",
    "(rcases {h} with h | h <;> simp_all)",
    "(induction x <;> simp_all)",
    "(induction a <;> simp_all [f_def])",
    "(split <;> omega)",
    "(split <;> simp_all)",
    "((repeat' split) <;> grind)",
    "(rw [{h}])",
    "(rw [{h}] <;> simp)",
    "(rw [Nat.mul_comm] <;> simp)",
    "(subst_vars; simp)",
    "(subst_vars; rfl)",
    "bv_decide",
    "bv_decide",
    "ac_rfl",
    "(constructor <;> simp_all)",
    "(constructor <;> grind)",
    "(intros; simp_all; done)",
    "(by_cases hh : a ≤ b <;> simp [hh] <;> omega)",
    "(first | assumption | exact {h}.symm | contradiction)",
    "(exact absurd {h} (by simp))",
    "dsimp",
    "(have := {h}; grind)",
    "(refine ⟨?_, ?_⟩ <;> simp_all)",
    "(exact Eq.trans {h} (by simp))",
];

/// What a goal can be about, and what it's given to.
const FAMILIES: &[(&str, &[&str])] = &[
    ("of-all", ALL),
    ("of-all", ALL),
    ("of-all", ALL),
    ("of-all", GRIND),
    ("of-ints", INTEGERS),
    ("of-ints", INTEGERS),
    ("of-nats", INTEGERS),
    ("of-a-field", GRIND),
    ("of-a-ring", GRIND),
    ("of-an-order", GRIND),
    ("of-an-ordered-ring", GRIND),
    ("of-words", GRIND),
    ("of-types-by-terms", GRIND),
    ("of-sets", GRIND),
    ("of-sets", GRIND),
];

struct Goals(Random);

impl Goals {
    /// A term of the kind `kind`, made of others up to `depth` below one another.
    fn term(&mut self, kind: &str, depth: usize) -> String {
        let (_, small, made) = KINDS
            .iter()
            .find(|k| k.0 == kind)
            .unwrap_or_else(|| panic!("no kind {kind}"));
        let of = if depth == 0 && !small.is_empty() || made.is_empty() {
            small
        } else {
            made
        };
        let mut rest: &str = self.0.pick(of);
        let mut t = String::new();
        while let Some((before, more)) = rest.split_once('{') {
            t.push_str(before);
            // (a brace of Lean's: a universe, a structure's fields)
            let hole = more
                .split_once('}')
                .filter(|(k, _)| KINDS.iter().any(|kind| kind.0 == k.trim_end_matches('.')));
            rest = match hole {
                Some((k, after)) => {
                    let below = match k.strip_suffix('.') {
                        Some(k) => self.term(k, 0),
                        None => self.term(k, depth.saturating_sub(1)),
                    };
                    t.push_str(&below);
                    after
                }
                None => {
                    t.push('{');
                    more
                }
            };
        }
        t + rest
    }

    /// A proposition of the kind `kind`, in one of two of others of it.
    fn proposition(&mut self, kind: &str, others: u64) -> String {
        if self.0.chance(others, 10) {
            let parts = self.0.pick(TOGETHER).split('@');
            let parts: Vec<&str> = parts.collect();
            let (last, before) = parts.split_last().expect("one at least");
            let all = before.iter().map(|b| {
                let p = self.proposition(kind, others / 2);
                format!("{b}{p}")
            });
            return all.collect::<String>() + last;
        }
        let depth = 1 + self.0.below(2);
        self.term(kind, depth)
    }

    /// Bounds on sums that leave little room, so that the solvers for linear problems have to split.
    fn narrow(&mut self) -> Vec<String> {
        let of = *self.0.pick(&[["i", "j", "k"], ["d1", "d2", "d3"]]);
        let sum = |goals: &mut Goals| {
            let all = of.iter().take(2 + goals.0.below(2usize));
            let all = all.map(|x| format!("({}) * {x}", goals.term("k", 0)));
            all.collect::<Vec<_>>().join(" + ")
        };
        let mut all = vec![];
        for _ in 0..1 + self.0.below(3) {
            let (e, c) = (sum(self), self.0.below(21i64) - 10);
            let more = match self.0.below(4) {
                0 => vec![
                    format!("{e} ≥ {c}"),
                    format!("{e} ≤ {c} + {}", self.0.below(3)),
                ],
                1 => vec![format!("{e} ≠ {c}"), format!("{e} ≤ {c}")],
                2 => vec![format!("{e} = {c}")],
                _ => vec![format!("{e} ≤ {c}")],
            };
            all.extend(more);
        }
        for x in of {
            let low = self.0.below(4i64) - 1;
            if self.0.chance(2, 3) {
                all.push(format!("{low} ≤ {x}"));
                all.push(format!("{x} ≤ {}", low + 1 + self.0.below(5i64)));
            }
        }
        if self.0.chance(1, 3) {
            all.push(format!("{} ≠ {}", of[0], of[1]));
        }
        all
    }

    /// Goal `n` of a file: `goal N theorem T (h0 : …) … : … := by …`.
    fn goal(&mut self, n: usize) -> String {
        let (kind, tactics) = *self.0.pick(FAMILIES);
        let (mut facts, tactics) = if self.0.chance(1, 8) {
            (self.narrow(), GRIND)
        } else {
            let facts = (0..1 + self.0.below(4)).map(|_| self.proposition(kind, 3));
            (facts.collect::<Vec<_>>(), tactics)
        };
        if self.0.chance(1, 6) {
            facts.push(self.proposition("of-all", 2));
        }
        // (one of the facts in the goal, so that some can be proved)
        let goal = match self.0.below(6) {
            0 | 1 => "False".into(),
            2 => format!("¬¬({})", self.0.pick(&facts)),
            3 => format!(
                "({}) ∨ {}",
                self.0.pick(&facts).clone(),
                self.proposition(kind, 0)
            ),
            _ => self.proposition(kind, 3),
        };
        let one = format!("h{}", self.0.below(facts.len()));
        let tactic = self.0.pick(tactics).replace("{h}", &one);
        let facts = facts.iter().enumerate();
        let facts: String = facts.map(|(i, f)| format!(" (h{i} : {f})")).collect();
        format!("goal {n} theorem T{facts} : {goal} := by {tactic}\n")
    }
}

/// File `i` of the corpus.
fn program(seed: u64, i: usize) -> String {
    let mut goals = Goals(Random::of_case(seed, i as u64));
    let goals: String = (0..EACH).map(|n| goals.goal(n)).collect();
    format!("{ABOUT}{goals}")
}

/// What a line of the program says of its goal, which it names first.
struct Said<'a> {
    goal: &'a str,
    /// What the tactic said, and what's left of the theorem.
    says: &'a str,
    /// How long all of that is, and its hash.
    whole: &'a str,
    /// How many names it took, and how many macro scopes.
    names: &'a str,
    scopes: &'a str,
}

impl Said<'_> {
    fn read(line: &str) -> Option<Said<'_>> {
        let (goal, says) = line.split_once(" says ")?;
        let (says, names) = says.strip_suffix(") names)")?.rsplit_once(", (")?;
        let (names, scopes) = names.split_once(", ")?;
        let (says, whole) = says.rsplit_once(" (")?;
        whole.split_once(" characters, ").is_some().then_some(Said {
            goal,
            says,
            whole,
            names,
            scopes,
        })
    }

    /// Whether it's `grind` that didn't prove it: what it says of that is an error, which comes first and leaves `sorry` in the place of a proof.
    /// (The term is written on more than one line where it's long.)
    fn grind_gives_up(&self) -> bool {
        let sorry = |w: &str| w == "sorry))" || w == "sorry)";
        self.says.starts_with("`grind` has failed") && self.says.split_whitespace().any(sorry)
    }
}

/// Whether stock Lean's line and slean's of a goal differ in what is known of Lean 4.37 and in nothing else:
/// - Where both say and leave the same, to the last character, slean may have taken more names or fewer. Lean 4.37's cache of types
///   (`BudgetedCache`) gives up a comparison after 64 steps, and a type that it has lost is worked out again, with new names: at a `match` with
///   three alternatives, say, whose body Lean makes anew each time it tries another equation. slean's engine has one term for both and finds
///   the type.
/// - Where `grind` gives up on both sides, it may do so at another limit or with other goals left. The goals are asked under `maxHeartbeats
///   8000`: where official Lean's `grind` runs out of them inside a solver it goes on without a word. slean counts fewer heartbeats for the same
///   work and comes further, up to `ringSteps`.
///
/// What is proved, by which term, and what any other tactic says is compared as on every version. (By kind and not by question: each number
/// draws other goals. How many there may be, [`MOST_KNOWN`] says.)
pub fn is_known(id: &str, theirs: &str, ours: &str) -> bool {
    if !id.starts_with("goal-fuzz/G") {
        return false;
    }
    let (Some(a), Some(b)) = (Said::read(theirs), Said::read(ours)) else {
        return false;
    };
    let names_alone = (a.says, a.whole) == (b.says, b.whole) && a.names != b.names;
    let as_known = names_alone || a.grind_gives_up() && b.grind_gives_up();
    // (on any other version such a line is a find)
    slean_base::lean_release::MINOR == 37 && a.goal == b.goal && a.scopes == b.scopes && as_known
}

/// How many of a whole run's lines may be excused so: 3 in 100. (On Lean 4.37.0, Dec 26, 2026, with ten numbers: 70 to 99 of 4,000.)
const MOST_KNOWN: usize = FILES * EACH * 3 / 100;

/// An error where in a run of so many `files`, if that's all of them, more lines are excused than [`MOST_KNOWN`].
pub fn known_in_bounds(files: usize, known: usize) -> Result<(), String> {
    let more = known.saturating_sub(MOST_KNOWN);
    if files < FILES || more == 0 {
        return Ok(());
    }
    Err(format!(
        "{known} of {} goals differ in what is known of Lean 4.37, {more} more than may (spec 027 FR72)",
        FILES * EACH
    ))
}

pub struct GoalFuzz;

impl Corpus for GoalFuzz {
    fn name(&self) -> &'static str {
        "goal-fuzz"
    }

    fn description(&self) -> &'static str {
        "random goals for grind, simp, omega, bv_decide and others (spec 027 FR72): what each says and proves compared"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        let seed = opts.seed.unwrap_or(SEED);
        let root = crate::corpus::dir_of_seed(ctx, "goal-fuzz", seed)?;
        let mut items = vec![];
        for i in 0..FILES {
            let file = format!("G{i:03}.lean");
            let id = format!("goal-fuzz/{file}");
            if !opts.selects(&id) {
                continue;
            }
            // One directory a file: each side runs in a fresh copy of it.
            let dir = root.join(format!("G{i:03}"));
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = dir.join(&file);
            std::fs::write(&path, program(seed, i))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            items.push(Item {
                id,
                task: Task::Cmd(CmdTask {
                    dir,
                    copy: true,
                    lean_path: vec![],
                    setup: vec![],
                    step: Step {
                        program: Program::Tool(Tool::Lean),
                        args: vec![file],
                    },
                    expect: vec![],
                    output: OutputMode::Questions,
                    inputs: vec![path],
                    timeout: Duration::from_secs(600),
                }),
                cost: 20.0,
                serial: false,
            });
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes: vec![format!(
                "{FILES} files of {EACH} goals each, from seed {seed}, under {}",
                root.display()
            )],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR72: on Lean 4.37 another count of names is excused where all else is the same, and `grind`'s giving up on both sides however it says
    /// so. A goal that one side alone proves is not, nor another proof, nor another tactic's words, nor another goal's line.
    #[test]
    fn what_is_known_of_4_37_excuses_names_and_two_failures_alone() {
        let line = |goal: &str, says: &str, hash: u64, names: &str| {
            format!("3: theorem {goal} says {says} (70 characters, {hash}, ({names}) names)")
        };
        let is = |a: &str, b: &str| is_known("goal-fuzz/G007.lean", a, b);
        let proof = "T : 1 = 1 := (some rfl) (5, (some 7))";
        let a = line("T : 1 = 1 := by grind", proof, 11, "707, 3");
        assert!(is(&a, &line("T : 1 = 1 := by grind", proof, 11, "702, 3")));
        assert!(is(&a, &line("T : 1 = 1 := by grind", proof, 11, "709, 3")));
        let other = "T : 1 = 1 := (some (Eq.refl 1)) (5, (some 9))";
        for b in [
            line("T : 1 = 1 := by grind", proof, 11, "702, 4"),
            line("T : 1 = 1 := by grind", other, 11, "702, 3"),
            line("T : 1 = 1 := by grind", proof, 12, "702, 3"),
            line("T : 1 = 1 := by simp", proof, 11, "702, 3"),
            "3: theorem T : 1 = 1 := by grind comes to the limit of heartbeats".into(),
            "3: theorem T : 1 = 1 := by grind says nothing".into(),
        ] {
            assert!(!is(&a, &b) && !is(&b, &a), "{b}");
        }
        let up = |at: &str| {
            format!(
                "`grind` has failed{at}, use `+verbose` ⏎ T : P := (some (fun h => sorry)) (5, (some 8))"
            )
        };
        let (up, at) = (up(""), up(" after reaching the threshold `(gen := 8)`"));
        let of = |says: &str| line("T : P := by grind", says, 13, "9, 3");
        assert!(is(&of(&up), &of(&at)) && is(&of(&at), &of(&up)));
        let simp = "Tactic `simp` failed ⏎ T : P := (some (fun h => sorry)) (5, (some 8))";
        // (`grind` said that it gave up, and something behind it proved the goal)
        let after = "`grind` has failed ⏎ T : P := (some rfl) (5, (some 7))";
        for b in [proof, simp, after] {
            assert!(!is(&of(&up), &of(b)) && !is(&of(b), &of(&up)), "{b}");
        }
        assert!(!is_known(
            "meta-fuzz/Q01.lean",
            &a,
            &line("T : 1 = 1 := by grind", proof, 11, "702, 3")
        ));
    }

    /// spec 027 FR72: a seed's goals are the same on every run, and others than another file's and another seed's; each is a line of its own
    /// with nothing left to be filled in; and there are some of each family, for many tactics.
    #[test]
    fn a_seeds_goals_are_the_same_on_every_run() {
        assert_eq!(program(SEED, 7), program(SEED, 7));
        assert_ne!(program(SEED, 7), program(SEED + 1, 7));
        assert_ne!(program(SEED, 7), program(SEED, 8));
        let all: Vec<String> = (0..FILES).map(|i| program(SEED, i)).collect();
        let goals = all
            .iter()
            .map(|p| p.strip_prefix(ABOUT).expect("what they're about"));
        let goals: Vec<&str> = goals.flat_map(|g| g.lines()).collect();
        let asked = goals.iter().filter(|g| g.starts_with("goal "));
        let asked: std::collections::HashSet<&&str> = asked.collect();
        assert!(asked.len() > FILES * EACH * 9 / 10, "{}", asked.len());
        for (kind, ..) in KINDS {
            let left = goals.iter().find(|g| g.contains(&format!("{{{kind}")));
            assert_eq!(left, None);
        }
        assert!(!goals.iter().any(|g| g.contains("{h}") || g.contains('@')));
        for (_, tactics) in FAMILIES {
            for t in *tactics {
                let t = t.split("{h}").next().unwrap().lines().next().unwrap();
                assert!(goals.iter().any(|g| g.contains(t)), "{t}");
            }
        }
    }
}
