//! spec 043 FR29: `cargo xtask edit-plans`. A file of random commands, each of which can read what the ones above it left, goes
//! through random edits in slean's language server, some of them sent while it still works on the one before. What the server says
//! of the last text has to be what stock Lean's says of it. The plans are random; a seed's are the same each time. (After an edit
//! the server gives back every command below it that read nothing which the edit changed. Each of its mistakes was a way to read
//! something that nobody had thought of, and a test with a file for each way only has those that somebody did.)

use crate::lsp_replay::{Lsp, file_uri, places_in, same_answer, sorted, uses_of};
use crate::util::{Args, jobs, par_map, repo_root, stock_dir};
use serde_json::{Value, json};
use slean_base::random::Random;
use slean_oracle::asked::Cases;
use slean_oracle::fetch::remove_tree;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command as Process;
use std::time::{Duration, Instant};

pub const USAGE: &str = "  edit-plans [--toolchain DIR] [--stock DIR] [--seed N] [--plans N] [--only I] [--jobs N]
      Checks spec 043 FR29: files of random commands that read what the ones above them left go through random edits in slean's
      language server. Its messages, goals, hovers, definitions, uses, symbols and colours of the last version must be what stock
      Lean's server (DIR, default $LEAN_SYSROOT) says of that text. N plans (default 600) of a seed (default 1), or its plan I alone;
      slean's toolchain is DIR (default target/slean-toolchain). A wrong plan is made as short as it goes and stays in
      target/edit-plans, in the form of tests/lsp-edits.
";

/// The module that the files import, with the commands that read.
const KIT: &str = include_str!("edit_plans/kit.lean");

/// How long a server has for a version. (A machine that a full check fills gives it little.)
const TIMEOUT: Duration = Duration::from_secs(300);

/// What a command declares, and what one below it can ask about.
#[derive(Clone, Copy, PartialEq, Debug)]
enum What {
    /// A `Nat`.
    Number,
    /// A function on `Nat`.
    Function,
    Statement,
    Type,
    Structure,
    /// A word of the term syntax.
    Word,
    /// One of the command syntax.
    Order,
}
use What::{Function, Number, Order, Statement, Structure, Type, Word};

impl What {
    /// How a command names the one called `name`, or what it asks about where the file has none.
    fn said(self, name: Option<&str>) -> String {
        match (self, name) {
            (Word, Some(n)) => format!("tok_{n}"),
            (Order, Some(n)) => format!("cmd_{n}"),
            (_, Some(n)) => n.to_string(),
            (Number, None) => "Nat.zero".into(),
            (Function, None) => "Nat.succ".into(),
            (Statement, None) => "Nat.add_comm".into(),
            (Type, None) => "Nat".into(),
            (Structure, None) => "Prod".into(),
            (Word, None) => "0".into(),
            (Order, None) => "scope".into(),
        }
    }
}

/// A kind of command: how often it comes, what it declares, what it asks about, and its text. There `{n}` is its name, `{k}` a
/// number, `{u}` a sum of numbers declared above it, `{o}` what it asks about, `{nap}` a tactic that takes a while, or nothing, and
/// `{proof}`, `{end}`, `{t}`, `{d}`, `{opt}`, `{attr}` one of [`PROOFS`], of [`ENDS`], a type, a digit, an option, an attribute.
struct Kind(u64, Option<What>, &'static [What], &'static str);

const ANY: &[What] = &[Statement, Number, Function, Type];

const KINDS: &[Kind] = &[
    Kind(5, Some(Number), &[], "def {n} : Nat := {k} + {u}"),
    Kind(3, Some(Number), &[], "abbrev {n} : Nat := {k} + {u}"),
    Kind(
        1,
        Some(Number),
        &[],
        "/-- text {k} -/\n@[kit] def {n} : Nat := {u} + {k}",
    ),
    Kind(1, Some(Number), &[], "private def {n} : Nat := {u} + {k}"),
    Kind(
        1,
        Some(Number),
        &[],
        "@[irreducible] def {n} : Nat := {u} + {k}",
    ),
    Kind(
        1,
        Some(Number),
        &[],
        "noncomputable def {n} : Nat := {u} + {k}",
    ),
    Kind(1, Some(Number), &[], "opaque {n} : Nat := {u} + {k}"),
    Kind(2, Some(Number), &[], "made {n} {k}"),
    Kind(
        1,
        Some(Number),
        &[],
        "def {n} : Nat := (List.range {k}).foldl (· + ·) ({u})",
    ),
    Kind(
        2,
        Some(Number),
        &[],
        "def {n} : Nat := match {u} with\n  | 0 => {k}\n  | m + 1 => m + {k}",
    ),
    Kind(1, Some(Number), &[Word], "def {n} : Nat := {o} + {k}"),
    Kind(
        2,
        Some(Function),
        &[],
        "def {n} : Nat → Nat\n  | 0 => {k}\n  | m + 1 => {n} m + {u}",
    ),
    Kind(
        1,
        Some(Function),
        &[],
        "def {n} (a : Nat) : Nat := if h : a < {k} then a else {n} (a / 2)\ntermination_by a\ndecreasing_by {nap}omega",
    ),
    Kind(
        1,
        Some(Function),
        &[],
        "def {n} (a : Nat) : String := s!\"{a} \" ++ told\n#eval {n} {k}",
    ),
    Kind(
        8,
        Some(Statement),
        &[],
        "theorem {n} : {u} + {k} = {k} + ({u}) := {proof}",
    ),
    Kind(
        3,
        Some(Statement),
        &[Statement],
        "theorem {n} : {k} = {k} := by {nap}have := @{o}; rfl",
    ),
    Kind(
        2,
        Some(Statement),
        &[],
        "@[simp] theorem {n} (n : Nat) : n + {k} * 0 + {u} = n + ({u}) := by {nap}simp",
    ),
    Kind(
        2,
        Some(Statement),
        &[],
        "theorem {n} : {u} = {k} := by {nap}first | decide | sorry",
    ),
    Kind(1, Some(Statement), &[], "axiom {n} : {u} = {k}"),
    Kind(
        1,
        Some(Statement),
        &[],
        "theorem {n} : {u} + 1 = {k} := by\n  {nap}decide",
    ),
    Kind(
        1,
        Some(Statement),
        &[],
        "theorem {n} : ∃ x, x = {u} + {k} := ⟨_, rfl⟩",
    ),
    Kind(
        1,
        Some(Statement),
        &[],
        "theorem {n} (x y{k} : Nat) (h : x = {u}) : x = {u} := by {nap}exact h",
    ),
    Kind(
        1,
        Some(Statement),
        &[],
        "set_option {opt} in\ntheorem {n} (x : Nat) : {u} ≤ {u} + {k} := by {nap}omega",
    ),
    Kind(
        1,
        Some(Statement),
        &[],
        "theorem {n} (h : v{d} = 1) : 1 = v{d} := by {nap}omega",
    ),
    Kind(1, Some(Statement), &[], "theorem {n} : {u} = := by simp"),
    Kind(
        5,
        Some(Statement),
        &[Statement],
        "theorem {n} : {k} = {k} := by\n  tells {o}\n  {nap}{end}",
    ),
    Kind(
        3,
        Some(Statement),
        &[Statement],
        "theorem {n} : weighs {o} := by\n  {nap}{end}",
    ),
    Kind(
        2,
        Some(Statement),
        &[Type],
        "theorem {n} : Which.which {o} = \"Nat\" := rfl",
    ),
    Kind(1, None, &[], "example : {u} + {k} = {k} + ({u}) := {proof}"),
    Kind(2, Some(Type), &[], "abbrev {n} : Type := {t}"),
    Kind(3, Some(Type), &[], "typ {n} {t}"),
    Kind(
        1,
        Some(Structure),
        &[],
        "structure {n} where\n  a : Nat := {k}\n  b{k} : Bool := true\n  deriving Repr",
    ),
    Kind(1, None, &[Structure], "#eval ({ a := {k} } : {o})"),
    Kind(1, None, &[Structure], "deriving instance BEq for {o}"),
    Kind(
        1,
        None,
        &[],
        "inductive {n} | a | b{k}\n  deriving Repr, DecidableEq\n#eval {n}.b{k}",
    ),
    Kind(
        1,
        None,
        &[Type],
        "instance {n} : Which {o} := ⟨\"another {k}\"⟩",
    ),
    Kind(
        1,
        None,
        &[],
        "local instance {n} : Which Nat := ⟨\"mine {k}\"⟩",
    ),
    Kind(3, None, &[Type], "#eval Which.which {o}"),
    Kind(
        1,
        Some(Word),
        &[],
        "macro \"tok_{n}\" : term => `({k} + {u})",
    ),
    Kind(1, Some(Word), &[], "notation \"tok_{n}\" => ({k} + {u})"),
    Kind(2, None, &[Word], "#eval {o}"),
    Kind(
        1,
        Some(Order),
        &[],
        "elab \"cmd_{n}\" : command => do logInfo m!\"{k} and {({u} : Nat)}\"",
    ),
    Kind(2, None, &[Order], "{o}"),
    Kind(3, None, &[Number, Function], "#check @{o}.eq_1"),
    Kind(
        1,
        None,
        &[Number],
        "example : {o} = {k} := by {nap}simp [{o}]",
    ),
    Kind(
        1,
        None,
        &[Number],
        "example : {o} = {k} := by {nap}with_reducible rfl",
    ),
    Kind(
        1,
        None,
        &[Function],
        "example : {o} 1 = {o} 1 + 0 := by {nap}simp [{o}]",
    ),
    Kind(7, None, &[Statement], "#print axioms {o}"),
    Kind(1, None, ANY, "#print axioms {o}"),
    Kind(2, None, ANY, "#print {o}"),
    Kind(1, None, ANY, "#check {o}"),
    Kind(1, None, ANY, "says {o}"),
    Kind(3, None, ANY, "valueof {o}"),
    Kind(2, None, ANY, "where {o}"),
    Kind(3, None, ANY, "above {o}"),
    Kind(
        1,
        None,
        ANY,
        "run_cmd logInfo m!\"{(← getEnv).contains `{o}} {← getCurrNamespace}\"",
    ),
    Kind(2, None, ANY, "attribute [{attr}] {o}"),
    Kind(3, None, &[], "#eval {u} + {k}"),
    Kind(1, None, &[], "#reduce {u} + {k}"),
    Kind(
        1,
        None,
        &[],
        "/-- info: {k} -/\n#guard_msgs in #eval {u} + 3",
    ),
    Kind(2, None, &[], "names"),
    Kind(1, None, &[], "kits"),
    Kind(1, None, &[], "simps"),
    Kind(2, None, &[], "scope"),
    Kind(4, None, &[], "textlen"),
    Kind(2, None, &[], "keeps {d}"),
    Kind(2, None, &[], "kept"),
    Kind(1, None, &[], "nap {k}"),
    Kind(2, None, &[], "set_option {opt}"),
    Kind(1, None, &[], "variable (v{d} : Nat)"),
    Kind(1, None, &[], "universe u{k}"),
    Kind(
        1,
        None,
        &[],
        "namespace N{d}\ndef {n} : Nat := {k}\nend N{d}\nopen N{d}",
    ),
    Kind(1, None, &[], "namespace N{d}"),
    Kind(1, None, &[], "section"),
    Kind(1, None, &[], "end"),
    Kind(1, None, &[], "-- line {k}"),
    Kind(1, None, &[], "/-! text {k} -/"),
];

/// The ways to prove `{u} + {k} = {k} + ({u})`, of which some rest on an axiom.
const PROOFS: [&str; 10] = [
    "by {nap}omega",
    "by {nap}simp",
    "Nat.add_comm ..",
    "by {nap}rw [Nat.add_comm]",
    "by\n  have h : {k} = {k} := rfl\n  {nap}exact Nat.add_comm _ _",
    "by {nap}grind",
    "by {nap}decide",
    "by {nap}native_decide",
    "by {nap}sorry",
    "cheat _",
];

/// The ways to end a proof of `a = a`, or of `True`, whose first steps are kept where only this is another one (spec 043 FR43).
const ENDS: [&str; 5] = [
    "simp",
    "first | rfl | trivial",
    "skip; simp",
    "first | exact rfl | exact trivial",
    "sorry",
];

const OPTIONS: [&str; 6] = [
    "pp.explicit true",
    "pp.all false",
    "linter.kit false",
    "linter.unusedVariables false",
    "autoImplicit true",
    "pp.fieldNotation false",
];

const ATTRIBUTES: [&str; 6] = [
    "local simp",
    "irreducible",
    "reducible",
    "kit",
    "-simp",
    "semireducible",
];

/// How the files begin.
const HEADERS: [&str; 3] = [
    "import Kit\nopen Lean Elab Command Term Meta Tactic\n\n",
    "import Kit\n\n",
    "import Kit\nopen Lean\nset_option pp.universes true\n\n",
];

/// How long a tactic takes, in milliseconds: an edit comes before it's through, or slean keeps the proof.
const NAPS: [u64; 6] = [0, 0, 0, 10, 40, 120];

/// What follows a command.
const BEHIND: [&str; 6] = ["\n", "\n", "\n", "\n\n", "\n\n\n", "\n-- a line\n"];

/// A command of a plan's file.
#[derive(Clone, Debug)]
struct Command {
    /// Its place in [`KINDS`].
    kind: usize,
    name: String,
    k: u64,
    proof: usize,
    nap: u64,
    /// The numbers above it that it has a sum of.
    uses: Vec<String>,
    /// What it asks about.
    of: String,
    /// What follows it.
    behind: &'static str,
}

impl Command {
    fn text(&self) -> String {
        let nap = match self.nap {
            0 => String::new(),
            ms => format!("nap {ms}; "),
        };
        let uses = match self.uses.is_empty() {
            true => "0".to_string(),
            false => self.uses.join(" + "),
        };
        let one_of = |all: &[&'static str]| all[self.k as usize % all.len()].to_string();
        let places = [
            ("{proof}", PROOFS[self.proof].to_string()),
            ("{end}", ENDS[self.proof % ENDS.len()].to_string()),
            ("{nap}", nap),
            ("{n}", self.name.clone()),
            ("{k}", self.k.to_string()),
            ("{u}", uses),
            ("{o}", self.of.clone()),
            ("{d}", (self.k % 10).to_string()),
            ("{t}", one_of(&["Nat", "Bool", "String"])),
            ("{opt}", one_of(&OPTIONS)),
            ("{attr}", one_of(&ATTRIBUTES)),
        ];
        let text = KINDS[self.kind].3.to_string();
        let filled = places.iter().fold(text, |t, (at, x)| t.replace(at, x));
        filled + self.behind
    }

    /// Whether it asks about what `other` declares.
    fn reads(&self, other: &Command) -> bool {
        let declared = KINDS[other.kind].1;
        self.uses.contains(&other.name)
            || declared.is_some_and(|what| self.of == what.said(Some(&other.name)))
    }
}

/// The numbers that `all` declares.
fn numbers(all: &[Command]) -> Vec<&Command> {
    let is = |c: &&Command| KINDS[c.kind].1 == Some(Number);
    all.iter().filter(is).collect()
}

/// Up to two numbers that `above` declares.
fn uses(r: &mut Random, above: &[Command]) -> Vec<String> {
    let mut all = numbers(above);
    r.shuffle(&mut all);
    all.iter()
        .take(r.below(3))
        .map(|c| c.name.clone())
        .collect()
}

/// What a command of the kind `kind` asks about below `above`: mostly what was declared last.
fn asked(r: &mut Random, kind: usize, above: &[Command]) -> String {
    let Kind(_, _, asks, _) = KINDS[kind];
    if asks.is_empty() {
        return String::new();
    }
    let declared = |c: &&Command| KINDS[c.kind].1.is_some_and(|what| asks.contains(&what));
    let all: Vec<&Command> = above.iter().filter(declared).collect();
    let Some(last) = all.len().checked_sub(1) else {
        return r.pick(asks).said(None);
    };
    let of = match r.chance(1, 2) {
        true => all[last - r.below(last.min(2) + 1)],
        false => *r.pick(&all),
    };
    let what = KINDS[of.kind].1.expect("it was declared");
    what.said(Some(&of.name))
}

/// One of the kinds that `of` takes, each as often as it says.
fn kind(r: &mut Random, of: impl Fn(&Kind) -> bool) -> usize {
    let all = KINDS.iter().enumerate().filter(|(_, k)| of(k));
    let all: Vec<usize> = all.flat_map(|(i, k)| vec![i; k.0 as usize]).collect();
    *r.pick(&all)
}

/// A new command below `above`; `named` counts the names given.
fn command(r: &mut Random, above: &[Command], named: &mut usize) -> Command {
    let kind = kind(r, |_| true);
    *named += 1;
    Command {
        kind,
        name: format!("c{named}"),
        k: r.below(8) + 1,
        proof: r.below(PROOFS.len()),
        nap: *r.pick(&NAPS),
        uses: uses(r, above),
        of: asked(r, kind, above),
        behind: *r.pick(&BEHIND),
    }
}

/// `all` after an edit. Half of them leave most of what follows as it was, so the server gives it back: another proof, or another
/// number of lines. Most others change what a command below asks about. Where the edit before, of `before`, gave a proof another end,
/// half of them give a theorem another proof that this one's first step or its statement tells of: Lean has kept these.
fn edited(
    r: &mut Random,
    before: Option<&[Command]>,
    all: &[Command],
    named: &mut usize,
) -> Vec<Command> {
    let mut new = all.to_vec();
    let of = |is: &dyn Fn(usize) -> bool| (0..all.len()).filter(|i| is(*i)).collect::<Vec<_>>();
    let proved = of(&|i| {
        let text = KINDS[all[i].kind].3;
        text.contains("{proof}") || text.contains("{end}")
    });
    let read = of(&|i| all[i + 1..].iter().any(|c| c.reads(&all[i])));
    let has_another_end = |c: &Command| {
        let was = before.into_iter().flatten().find(|b| b.name == c.name);
        KINDS[c.kind].3.contains("{end}") && was.is_some_and(|was| was.proof != c.proof)
    };
    let told = proved.iter().copied().filter(|i| {
        let below = all[i + 1..].iter();
        below
            .clone()
            .any(|c| has_another_end(c) && c.reads(&all[*i]))
    });
    let told: Vec<usize> = told.collect();
    if !told.is_empty() && r.chance(1, 2) {
        new[*r.pick(&told)].proof = r.below(PROOFS.len());
        return new;
    }
    match r.below(10) {
        0..4 if !proved.is_empty() => new[*r.pick(&proved)].proof = r.below(PROOFS.len()),
        4 => new[r.below(all.len())].behind = *r.pick(&BEHIND),
        5..8 if !read.is_empty() => {
            let c = &mut new[*r.pick(&read)];
            let declares = KINDS[c.kind].1;
            match r.below(6) {
                0 => c.kind = kind(r, |k| k.1 == declares && k.2.is_empty()),
                _ => c.k = c.k % 8 + 1,
            }
        }
        _ => {
            let i = r.below(all.len());
            match r.below(8) {
                0 | 1 => new.insert(i, command(r, &all[..i], named)),
                2 if all.len() > 4 => drop(new.remove(i)),
                3 => new.swap(i, r.below(all.len())),
                4 => new[i].nap = *r.pick(&NAPS),
                5 => new[i].uses = uses(r, &all[..i]),
                _ => new[i].k = r.below(8) + 1,
            }
        }
    }
    new
}

/// The versions of a file, how long after each one the next is sent (none: once the server is through with it), and the places
/// of the last one, line and character, that the server is asked about.
#[derive(Clone, Debug, PartialEq)]
struct Plan {
    versions: Vec<String>,
    after: Vec<Option<u64>>,
    places: Vec<(u64, u64)>,
}

/// The plan `i` of a seed.
fn plan(seed: u64, i: u64) -> Plan {
    let r = &mut Random::of_case(seed, i);
    let mut named = 0;
    let mut first: Vec<Command> = Vec::new();
    for _ in 0..r.below(10) + 8 {
        first.push(command(r, &first, &mut named));
    }
    let header = *r.pick(&HEADERS);
    let text =
        |all: &[Command]| header.to_string() + &all.iter().map(Command::text).collect::<String>();
    let mut all = vec![first];
    for _ in 0..r.below(5) + 1 {
        let last = &all[all.len() - 1];
        let (mut new, from) = match r.chance(1, 8) {
            true => (r.pick(&all).clone(), last),
            false => {
                let before = all.len().checked_sub(2).map(|i| &all[i][..]);
                (edited(r, before, last, &mut named), last)
            }
        };
        // (an edit that changes nothing is none)
        while text(&new) == text(from) {
            new = edited(r, None, &new, &mut named);
        }
        all.push(new);
    }
    let versions: Vec<String> = all.iter().map(|c| text(c)).collect();
    let after = [
        None,
        None,
        None,
        None,
        Some(0),
        Some(5),
        Some(20),
        Some(50),
        Some(100),
        Some(300),
    ];
    Plan {
        after: versions.iter().map(|_| *r.pick(&after)).collect(),
        places: places(r, &versions[versions.len() - 1]),
        versions,
    }
}

/// Places in `text` to ask about: where names begin, and any.
fn places(r: &mut Random, text: &str) -> Vec<(u64, u64)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut all = crate::lsp_replay::hover_positions(text);
    r.shuffle(&mut all);
    all.truncate(25);
    for _ in 0..25 {
        let line = r.below(lines.len());
        let length = lines[line].encode_utf16().count() as u64;
        all.push((line as u64, r.below(length + 1)));
    }
    all
}

/// What a server said of a text, by question.
type Answers = BTreeMap<String, Value>;

/// Whose server, with the kit that its own `lean` compiled.
struct Side {
    lean: PathBuf,
    kit: PathBuf,
    /// Stock Lean's server answers for uses from the version before until it has this one's.
    is_stock: bool,
}

struct Check {
    slean: Side,
    stock: Side,
    /// `target/edit-plans`.
    dir: PathBuf,
}

impl Check {
    /// The server of `side` gets the versions of `plan` one after the other, or its last alone: what it says of that.
    fn ask(
        &self,
        side: &Side,
        plan: &Plan,
        name: &str,
        last_alone: bool,
    ) -> Result<Answers, String> {
        let log = self.dir.join("logs").join(name);
        let kept = self.dir.join("cache");
        let crashes = log.with_extension("crashes");
        let _ = std::fs::remove_file(&crashes);
        let env = [
            ("LEAN_PATH", side.kit.display().to_string()),
            ("XDG_CACHE_HOME", kept.display().to_string()),
            ("SLEAN_CDN", "0".into()),
            ("SLEAN_INTERNAL_CRASHES", crashes.display().to_string()),
        ];
        let env = env.map(|(k, v)| (k.to_string(), v));
        let threads = ["-j8".to_string()];
        let mut lsp = Lsp::start(&side.lean, &threads, &self.dir, &env, Some(&log))?;
        lsp.initialize(&self.dir, TIMEOUT)?;
        let uri = file_uri(&self.dir.join("T.lean"));
        let from = if last_alone {
            plan.versions.len() - 1
        } else {
            0
        };
        let (mut messages, mut used) = (Value::Null, Vec::new());
        for (i, text) in plan.versions.iter().enumerate().skip(from) {
            let version = (i - from) as u64 + 1;
            lsp.send_version(&uri, version, text)?;
            match plan.after[i] {
                Some(ms) if i + 1 < plan.versions.len() => {
                    lsp.drain_for(Duration::from_millis(ms))?
                }
                _ => {
                    // (spec 043 FR12: who asks as soon as nothing is left to process gets this version's uses, which the fast report has made of
                    // two versions' while the commands below the edit run again)
                    let last = i + 1 == plan.versions.len() && !side.is_stock;
                    let at: &[_] = if last { &plan.places } else { &[] };
                    let asked = uses_of(&uri, at);
                    (_, messages, used) =
                        lsp.processed_and((&uri, version), asked, Instant::now(), TIMEOUT)?;
                }
            }
        }
        // (where a definition is, stock Lean's server says otherwise until it has read the index of every module)
        let last = json!({"uri": uri, "version": plan.versions.len() - from});
        lsp.ask("$/lean/waitForILeans", last, TIMEOUT)?;
        if side.is_stock {
            used = lsp.answers(uses_of(&uri, &plan.places), TIMEOUT)?;
        }
        let mut all = Answers::from([("messages".to_string(), json!(sorted(&messages)))]);
        for ((line, character), places) in plan.places.iter().zip(places_in(&uri, used)) {
            all.insert(format!("the uses at {}:{character}", line + 1), places);
        }
        let of = |uri: &str| json!({"textDocument": {"uri": uri}});
        for (what, method) in [
            ("symbols", "textDocument/documentSymbol"),
            ("colours", "textDocument/semanticTokens/full"),
            ("folds", "textDocument/foldingRange"),
        ] {
            all.insert(what.into(), lsp.ask(method, of(&uri), TIMEOUT)?);
        }
        let said = lsp.hovers(&uri, &plan.places, TIMEOUT)?;
        for (n, (line, character)) in plan.places.iter().enumerate() {
            for (m, (what, _)) in crate::lsp_replay::ASKED.iter().enumerate() {
                let answer = said[n * crate::lsp_replay::ASKED.len() + m].clone();
                all.insert(format!("the {what} at {}:{character}", line + 1), answer);
            }
        }
        lsp.stop();
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        let panics: Vec<&str> = log.lines().filter(|l| l.contains("PANIC")).collect();
        all.insert("panics".into(), json!(panics));
        // (Where a worker crashes, the server starts another one, which answers.)
        let crashed = std::fs::read_to_string(&crashes).unwrap_or_default();
        all.insert("crashes".into(), json!(crashed));
        Ok(all
            .into_iter()
            .map(|(q, a)| (q, self.at_home(side, &a)))
            .collect())
    }

    /// `answer` without the places of `side`'s files.
    fn at_home(&self, side: &Side, answer: &Value) -> Value {
        let toolchain = side
            .lean
            .parent()
            .and_then(Path::parent)
            .unwrap_or(&side.lean);
        let text = answer.to_string();
        let text = [(toolchain, "<lean>"), (&side.kit, "<kit>")]
            .iter()
            .fold(text, |t, (at, x)| t.replace(&at.display().to_string(), x));
        serde_json::from_str(&text).unwrap_or(Value::Null)
    }

    /// What's wrong with what slean's server says of a plan: nothing in most.
    fn wrong(&self, plan: &Plan, name: &str) -> Result<Vec<String>, String> {
        let stock =
            |n: usize, alone| self.ask(&self.stock, plan, &format!("{name}-stock-{n}"), alone);
        let mut theirs = vec![stock(0, true)?];
        let ours = match self.ask(&self.slean, plan, name, false) {
            Ok(ours) => ours,
            Err(e) => return Ok(vec![e]),
        };
        if differ(&ours, &theirs).is_empty() {
            return Ok(Vec::new());
        }
        // Lean keeps what stands above an edit, too, and its commands can say what was there before: what it says after the same
        // edits is right as well. And some of its answers are otherwise each time.
        let more = [(1, false), (2, false), (3, true)];
        let more = par_map(&more, more.len(), |&(n, alone)| stock(n, alone));
        theirs.extend(more.into_iter().collect::<Result<Vec<_>, _>>()?);
        Ok(differ(&ours, &theirs))
    }
}

/// The questions that `ours` answers as none of `theirs` does.
fn differ(ours: &Answers, theirs: &[Answers]) -> Vec<String> {
    let mut wrong = Vec::new();
    for (question, stock) in &theirs[0] {
        let Some(answer) = ours.get(question) else {
            wrong.push(format!("{question}: no answer"));
            continue;
        };
        let is = |other: &Answers| other.get(question).is_some_and(|o| same_answer(answer, o));
        if !theirs.iter().any(is) {
            wrong.push(format!("{question}: {}", between(answer, stock)));
        }
    }
    wrong
}

/// Where two answers part.
fn between(ours: &Value, stock: &Value) -> String {
    let short = |v: &Value| v.to_string().chars().take(400).collect::<String>();
    let (Some(a), Some(b)) = (ours.as_array(), stock.as_array()) else {
        return format!("{}, where stock Lean says {}", short(ours), short(stock));
    };
    let only = |x: &[Value], y: &[Value]| x.iter().filter(|v| !y.contains(v)).cloned().collect();
    let (a, b): (Vec<Value>, Vec<Value>) = (only(a, b), only(b, a));
    format!(
        "{} alone, stock Lean {}",
        short(&json!(a)),
        short(&json!(b))
    )
}

/// `plan` in the form of tests/lsp-edits.
fn scenario(plan: &Plan) -> String {
    let mut text = format!("-- lsp-edits: module Kit\n{KIT}-- lsp-edits: first version\n");
    for (i, version) in plan.versions.iter().enumerate() {
        if i > 0 {
            let after = plan.after[i - 1].map(|ms| format!(", after {ms} ms"));
            text += &format!("-- lsp-edits: next version{}\n", after.unwrap_or_default());
        }
        text += version.trim_end();
        text += "\n";
    }
    text
}

/// `plan` without all that it's wrong without, as far as `until`.
fn shorter(plan: &Plan, until: Instant, wrong: impl Fn(&Plan) -> bool) -> Plan {
    let mut plan = plan.clone();
    // Its versions, but for the last; then the commands, each from all versions at once.
    let mut i = 0;
    while i + 1 < plan.versions.len() && Instant::now() < until {
        let mut less = plan.clone();
        less.versions.remove(i);
        less.after.remove(i);
        match wrong(&less) {
            true => plan = less,
            false => i += 1,
        }
    }
    let mut known: Vec<String> = Vec::new();
    while Instant::now() < until {
        let all = plan.versions.iter().flat_map(|v| commands(v).1);
        let Some(one) = all.into_iter().find(|c| !known.contains(c)) else {
            break;
        };
        let mut less = plan.clone();
        for version in &mut less.versions {
            let (header, mut all) = commands(version);
            if let Some(i) = all.iter().position(|c| *c == one) {
                all.remove(i);
            }
            *version = header + &all.concat();
        }
        known.push(one);
        let still = less.versions.windows(2).all(|v| v[0] != v[1]);
        if still && wrong(&less) {
            plan = less;
        }
    }
    plan
}

/// `text`'s header, with the empty line behind it, and its commands: each from a line that isn't moved in to the next.
fn commands(text: &str) -> (String, Vec<String>) {
    let (header, rest) = text.split_once("\n\n").unwrap_or((text, ""));
    let mut all: Vec<String> = Vec::new();
    for line in rest.split_inclusive('\n') {
        let goes_on = line.trim().is_empty()
            || line.starts_with(' ')
            || ["termination_by", "decreasing_by", "end N", "open N"]
                .iter()
                .any(|w| line.starts_with(w));
        match all.last_mut() {
            Some(last) if goes_on => last.push_str(line),
            _ => all.push(line.to_string()),
        }
    }
    (format!("{header}\n\n"), all)
}

/// `cargo xtask edit-plans`.
pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let options = ["toolchain", "stock", "seed", "plans", "only", "jobs"];
    let args = Args::parse(args, &options)?;
    args.check(&options)?;
    let number = |name: &str, default: u64| match args.value(name) {
        Some(n) => n.parse().map_err(|e| format!("--{name} {n}: {e}")),
        None => Ok(default),
    };
    let seed = number("seed", 1)?;
    let plans: Vec<u64> = match args.value("only") {
        Some(_) => vec![number("only", 0)?],
        None => (0..number("plans", 600)?).collect(),
    };
    let dir = repo_root().join("target/edit-plans");
    remove_tree(&dir)?;
    std::fs::create_dir_all(dir.join("logs")).map_err(|e| format!("{}: {e}", dir.display()))?;
    let side = |toolchain: PathBuf, name: &str, is_stock| {
        let lean = toolchain.join("bin/lean");
        let lean = std::fs::canonicalize(&lean).map_err(|e| format!("{}: {e}", lean.display()))?;
        let kit = dir.join(name);
        compile(&lean, &kit)?;
        Ok::<_, String>(Side {
            lean,
            kit,
            is_stock,
        })
    };
    let slean = args.value("toolchain").map(PathBuf::from);
    let slean = slean.unwrap_or_else(|| repo_root().join("target/slean-toolchain"));
    let check = Check {
        slean: side(slean, "kit-slean", false)?,
        stock: side(stock_dir(args.value("stock"))?, "kit-stock", true)?,
        dir: dir.clone(),
    };
    // (each has two servers with eight threads, which wait for one another most of the time)
    // (measured: 44 at once hold 36 GiB)
    let jobs = jobs(&args, 210 * slean_oracle::room::MIB).div_ceil(4);
    let started = Instant::now();
    let found = par_map(&plans, jobs, |&i| {
        check.wrong(&plan(seed, i), &i.to_string())
    });
    let took = started.elapsed().as_secs();
    let (mut bad, mut undecided) = (Vec::new(), Vec::new());
    let mut key = slean_oracle::hash::KeyBuilder::new("edit-plans");
    key.str(KIT);
    for i in &plans {
        key.str(&format!("{:?}", plan(seed, *i)));
    }
    let mut said = Cases::new(key.finish());
    for (i, wrong) in plans.iter().zip(found) {
        match wrong {
            Ok(wrong) if wrong.is_empty() => {}
            Ok(wrong) => {
                bad.push((*i, wrong));
                said.wrong.insert(format!("plan {i}"));
            }
            Err(e) => {
                undecided.push(format!("plan {i}: stock Lean: {e}"));
                (said.left_out).insert(format!("plan {i}"), format!("stock Lean: {e}"));
            }
        }
    }
    println!("{}", said.line());
    println!(
        "edit-plans, seed {seed}: {} files with their edits in {took} s; {} aren't as stock Lean's server says; {} it didn't answer",
        plans.len(),
        bad.len(),
        undecided.len(),
    );
    // Three of them, made short, for whoever repairs it.
    let first: Vec<&(u64, Vec<String>)> = bad.iter().take(3).collect();
    let short = par_map(&first, first.len(), |(i, wrong)| {
        let until = Instant::now() + Duration::from_secs(180);
        let still = |p: &Plan| {
            check
                .wrong(p, &format!("{i}-less"))
                .is_ok_and(|w| !w.is_empty())
        };
        let less = shorter(&plan(seed, *i), until, still);
        let file = dir.join(format!("{seed}-{i}.lean"));
        std::fs::write(&file, scenario(&less)).map_err(|e| format!("{}: {e}", file.display()))?;
        let wrong = wrong[..wrong.len().min(4)].join("\n  ");
        Ok(format!("plan {i} ({}):\n  {wrong}", file.display()))
    });
    let mut said = short.into_iter().collect::<Result<Vec<String>, String>>()?;
    said.extend(
        bad.iter()
            .skip(3)
            .map(|(i, wrong)| format!("plan {i}: {}", wrong[0])),
    );
    if undecided.len() * 20 > plans.len() {
        said.extend(undecided);
    }
    match said.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "edit-plans (again: --seed {seed} --only PLAN):\n{}",
            said.join("\n")
        )),
    }
}

/// Compiles the kit with `lean` into `dir`.
fn compile(lean: &Path, dir: &Path) -> Result<(), String> {
    let failed = |e: std::io::Error| format!("{}: {e}", dir.display());
    std::fs::create_dir_all(dir).map_err(failed)?;
    std::fs::write(dir.join("Kit.lean"), KIT).map_err(failed)?;
    let mut run = Process::new(lean);
    run.args(["-o", "Kit.olean", "Kit.lean"])
        .current_dir(dir)
        .env_remove("LEAN_SYSROOT");
    let out = run
        .output()
        .map_err(|e| format!("{}: {e}", lean.display()))?;
    match out.status.success() {
        true => Ok(()),
        false => Err(format!(
            "{} on the kit: {}",
            lean.display(),
            String::from_utf8_lossy(&out.stdout)
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR29: a seed's plan is the same each time and another seed's is another; each version is another one than the one
    /// before; and the plans have every kind of command, with a proof of each kind and edits that come at once and after a while.
    #[test]
    fn a_plan_is_its_seeds() {
        assert_eq!(plan(3, 7), plan(3, 7));
        assert!(plan(3, 7) != plan(3, 8) && plan(3, 7) != plan(4, 7));
        let all: Vec<Plan> = (0..300).map(|i| plan(1, i)).collect();
        assert!(all.iter().all(|p| p.versions.len() == p.after.len()));
        let edits = || all.iter().flat_map(|p| p.versions.windows(2));
        assert!(edits().all(|v| v[0] != v[1]));
        let text = |i: usize| {
            all.iter()
                .flat_map(|p| &p.versions)
                .any(|v| v.contains(start(i)))
        };
        // The words with which a kind's text begins, up to what's filled in.
        fn start(i: usize) -> &'static str {
            KINDS[i].3.split('{').next().unwrap_or_default()
        }
        assert!((0..KINDS.len()).all(text));
        for proof in PROOFS {
            let end = proof.rsplit('}').next().unwrap_or_default();
            assert!(edits().any(|v| v[1].contains(end)), "{proof}");
        }
        // (and ones behind which another command's first step, or its statement, tells of a proof that the next edit changes)
        assert!(ENDS.iter().all(|end| edits().any(|v| v[1].contains(end))));
        assert!(all.iter().any(|p| p.after.contains(&Some(0))));
        assert!(all.iter().any(|p| p.after.contains(&Some(300))));
    }

    /// spec 043 FR29: what one server alone says is right where any of stock Lean's says it, too; a question without an answer
    /// is wrong.
    #[test]
    fn an_answer_is_right_where_stock_lean_gives_it() {
        let of = |said: &[(&str, Value)]| -> Answers {
            said.iter()
                .map(|(q, a)| (q.to_string(), a.clone()))
                .collect()
        };
        let first = of(&[("messages", json!(["a", "b"])), ("folds", json!([1]))]);
        let again = of(&[("messages", json!(["a", "c"])), ("folds", json!([1]))]);
        assert!(differ(&first, &[first.clone()]).is_empty());
        assert_eq!(
            differ(&again, &[first.clone()]),
            ["messages: [\"c\"] alone, stock Lean [\"b\"]"]
        );
        assert!(differ(&again, &[first.clone(), again.clone()]).is_empty());
        let less = of(&[("messages", json!(["a", "b"]))]);
        assert_eq!(differ(&less, &[first]), ["folds: no answer"]);
    }

    /// spec 043 FR29: a wrong plan loses every version and command that it's wrong without. A command goes out of each version by
    /// itself, so that one that was edited stays where only its old form matters.
    #[test]
    fn a_wrong_plan_is_made_short() {
        let version = |k: u64| {
            let rest = "names\ntheorem b : a = 1 := by\n  rfl\nkits\n";
            format!("{}def a : Nat := {k}\n\n{rest}", HEADERS[1])
        };
        let plan = Plan {
            versions: [1, 2, 1, 3].map(version).to_vec(),
            after: vec![None, Some(5), None, None],
            places: vec![(2, 4)],
        };
        let wrong = |p: &Plan| {
            let was = p.versions.iter().any(|v| v.contains("Nat := 2"));
            let last = &p.versions[p.versions.len() - 1];
            was && last.contains("Nat := 3") && last.contains("by\n  rfl")
        };
        let until = Instant::now() + Duration::from_secs(60);
        let less = shorter(&plan, until, wrong);
        let short = |k: u64| version(k).replace("names\n", "").replace("kits\n", "");
        assert_eq!(less.versions, [short(2), short(3)]);
        assert_eq!(less.after, [Some(5), None]);
        let text = scenario(&less);
        assert_eq!(crate::lsp_replay::marks(&text).len(), 2);
        let first = format!("\n-- lsp-edits: first version\n{}", HEADERS[1]);
        assert!(text.contains(&first) && text.contains("next version, after 5 ms\n"));
    }
}
