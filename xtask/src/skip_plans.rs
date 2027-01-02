//! spec 043 FR34: `cargo xtask skip-plans`: random edits one after another in a small project, with the builds that people make between them, and whether
//! `lake build` leaves what a build from nothing does.
//!
//! A plan is a project of a few modules, each of declarations that others may ask for and of commands that ask for some, whether they're there or not
//! ([`Item`]). Then one step after another changes it: a declaration comes, goes, gets another name or says something else (a proof, a statement, a value, an
//! instance, a `simp` lemma, a notation); an import comes or goes; a module gets an error, and is repaired some steps later; a module is as it was before.
//! Several edits can come before a build, one can be saved while a build runs, or while two run that nobody waits for in between, a build can be stopped at
//! any moment, and one process can build twice, with an edit between. After a build that nobody disturbed each file has to be what a build from nothing
//! gives, or, where that fails, each file that it leaves. In some plans stock Lake builds in the same directory between two of slean's builds, and the text may
//! go back to what slean built last: from then on each build has to say what one from nothing says.
//! Where a process of a build from nothing ends because it runs a function whose code it hasn't ([`HAS_NO_CODE`]), stock Lean's build of the same files has to say
//! the same: both of the builds that are compared otherwise are slean's.
//!
//! In half of the plans the project's library needs a directory ([`DATA`]), whose files come, go and change as well, and some of its modules ask for one of them or for all.
//! Where one of these changes while a build runs, they never come to be as they were when that build began ([`Plan::began`]): Lake goes by what it saw of them at the
//! beginning, so a module that asked for the file later says something else than its trace, and stock Lake, too, gives that one back where the files are so again.
//!
//! The plans go through both kinds of modules, those of the module system and the others, and through builds with Lake's artifact cache and without. In half
//! of them the first modules are those of packages beside the project; modules with the same imports share these, and some have an extension that keeps something of
//! an import or writes into a reference at it; one or two of these have them in one pack from some step on, as an install leaves them.

use crate::skip_cases::{Build, Package, beside, lakefile_in_lean};
use crate::util::{Args, par_map, repo_root};
use slean_base::random::Random;
use slean_oracle::asked::Cases;
use slean_oracle::hash::{H, KeyBuilder};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str = "  skip-plans [--toolchain DIR] [--stock DIR | --other DIR] [--seed N] [--plans N] [--steps N] [--only K] [--jobs N]
      Random edits of small projects, one after another, saved between builds and while one runs, also of a build that's stopped (spec 043 FR34):
      after each build that nobody disturbed every file is what a build from nothing gives. In a third of the plans stock Lake (--stock, default
      LEAN_SYSROOT) builds there now and then, too, or the other slean of the toolchain --other. --only: the plan of that number alone (its directory, target/skip-plans/K, has each build's
      log). Default: 200 plans of 12 steps, seed 1.
";

/// How many names each module's declarations have. (Another one's now and then: whoever imports two that have one doesn't build.)
const NAMES: usize = 3;

/// Something in a module: a declaration of the name `n<name>` in one of the ways of [`DECLARES`], or a command that asks for it in one of those of [`ASKS`].
#[derive(Clone, PartialEq, Debug)]
struct Item {
    name: usize,
    says: &'static str,
    /// What a command that declares something itself calls that: another one in each module, and for good.
    own: usize,
}

/// `NAME` is the item's name, `NOTE` a token that goes by it. (Each may fail, by what its module imports: that's no error of the module's.)
const DECLARES: &[&str] = &[
    "def NAME : Nat := 3",
    "def NAME : Nat := 4",
    "/-- What it is. -/\ndef NAME : Nat := 3",
    "/-- What it was. -/\ndef NAME : Nat := 3",
    "def NAME : Nat := base 1",
    "def NAME (n : Nat) : Nat := n * 2",
    "def NAME (n : Nat) : Nat := n * 2 + 1",
    "@[inline] def NAME (n : Nat) : Nat := base n",
    "@[implemented_by base] def NAME (n : Nat) : Nat := n",
    // (whoever only asks for another name is told nothing of these)
    "@[deprecated base (since := \"2026-01-01\")] def NAME (n : Nat) : Nat := n * 2",
    "@[deprecated base (since := \"2026-01-02\")] theorem NAME : 1 + 1 = 2 := rfl",
    "@[extern \"lean_nat_succ\"] def NAME (n : Nat) : Nat := n * 2",
    "@[export c_NAME] def NAME (n : Nat) : Nat := n * 2",
    "@[specialize] def NAME (n : Nat) (f : Nat → Nat := (· + 1)) : Nat := f n",
    "@[nospecialize] def NAME (n : Nat) (f : Nat → Nat := (· + 1)) : Nat := f n",
    "class NAME (α : Type) where\n  x : Nat",
    "class NAME (α : outParam Type) where\n  x : Nat",
    "structure NAME (α : Type) where\n  x : Nat",
    "@[match_pattern] abbrev NAME (n : Nat) : Nat := n + 1",
    "theorem NAME : 1 + 1 = 2 := rfl",
    "theorem NAME : 1 + 1 = 2 := by decide",
    "theorem NAME : 1 + 1 = 2 := Classical.byContradiction fun h => h rfl",
    "theorem NAME : 2 = 1 + 1 := rfl",
    "@[simp] theorem NAME : base 1 = 3 := by unfold base; rfl",
    "theorem NAME : base 1 = 3 := by unfold base; rfl",
    // (the same again by another proof, of the same axioms and with a helper of its own)
    "theorem NAME : 1 + 1 = 2 := id (by decide)",
    "theorem NAME : 1 + 1 = 2 := helped rfl\nwhere helped (h : 1 + 1 = 2) : 1 + 1 = 2 := by cases h; rfl",
    "@[simp] theorem NAME : base 1 = 3 := id (by unfold base; rfl)",
    "theorem NAME : base 1 = 3 := id (by unfold base; rfl)",
    "instance NAME : Val 7 := ⟨1⟩",
    "instance NAME : Val 7 := ⟨2⟩",
    "def NAME.z : Nat := 1",
    "abbrev NAME := Nat",
    "notation \"NOTE\" => 5",
    "notation \"NOTE\" => 6",
    "structure NAME where\n  x : Nat := 2\n  y : Nat",
    "structure NAME where\n  x : Nat := 3\n  y : Nat",
    "inductive NAME | a | b",
    // (a command stands behind it: `#guard_msgs` takes one)
    "-- a line more\nexample : True := trivial",
    // (an entry in a table of a program's: [`TABLES`])
    "def NAME : Nat := 3\n#eval puts `tags `NAME",
    "def NAME : Nat := 3\n#eval puts `sizes `NAME",
    "def NAME : Nat := 3\n#eval puts `more `NAME",
    "def NAME : Nat := 3\n#eval puts `words `NAME",
    "@[likes] def NAME : Nat := 3",
    "@[weighs] def NAME : Nat := 3",
    "@[weighs four] def NAME : Nat := 3",
];

/// Each module `K` has one: a function that comes to `CALLS` by several others, which nobody sees who only imports it: another module's, or `base` for the first
/// module's. An edit gives it another `ADDS`.
const DEEP: &str = "#guard_msgs (drop error) in
@[noinline, no_expose] def deepK (n : Nat) : Nat := c n + ADDS
where
  @[noinline] c (n : Nat) : Nat := b n + 0
  @[noinline] b (n : Nat) : Nat := a n + 0
  @[noinline] a (n : Nat) : Nat := by first | exact CALLS n | exact n";

/// Has the function that the module's own [`DEEP`] calls run while it's elaborated, by which it comes to all that that comes to.
const RUNS_DEEP: &str = "open Lean Elab Tactic in\nelab \"OWN\" : tactic => do logInfo m!\"it says {CALLS 5}\"\n#check (by OWN; trivial : True)";
/// What a process says that ends so: [`RUNS_DEEP`] runs a function that's imported with its code and calls one that's imported without. Stock Lean has no
/// error for that. (`checks::ASKED_FOR` lets the line pass that slean leaves of it.)
const HAS_NO_CODE: &str = "native implementation of external declaration 'deep";

/// `OWN` is a name of the command's own. (Each does well whatever is there.)
const ASKS: &[&str] = &[
    "def OWN : Nat := by first | exact NAME | exact NAME 5 | exact 0",
    "def OWN (n : Nat) : Nat := by first | exact NAME n + 1 | exact n",
    "def OWN (n : Nat) : Nat := by first | exact NAME n + 1 | exact n\n#eval OWN 3",
    "#eval NAME",
    "#eval NAME 3",
    RUNS_DEEP,
    RUNS_DEEP,
    RUNS_DEEP,
    RUNS_DEEP,
    RUNS_DEEP,
    RUNS_DEEP,
    ASKS_A_KEEPER,
    ASKS_A_KEEPER,
    ASKS_A_KEEPER,
    ASKS_A_KEEPER,
    ASKS_A_KEEPER,
    ASKS_A_KEEPER,
    "theorem OWN : True := by first | (have : NAME = 3 := rfl; trivial) | trivial",
    "theorem OWN : True := by first | (have : NAME = 3 := by native_decide; trivial) | trivial",
    "theorem OWN : 1 + 1 = 2 := by first | exact NAME | rfl\n#print axioms OWN",
    "#print axioms NAME",
    "#print NAME",
    // (by what a theorem states alone, and by its proof)
    "theorem OWN : 1 + 1 = 2 := by first | exact NAME | rfl",
    "theorem OWN : base 1 = 3 := by first | rw [NAME] | (unfold base; rfl)",
    "theorem OWN : base 1 = 3 := by first | (simp only [NAME]; done) | (unfold base; rfl)",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{((← getEnv).find? `NAME).map (·.type)}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{((← getEnv).find? `NAME).bind (·.value? true)}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{match (← getEnv).find? `NAME with | some (.thmInfo { value, .. }) => value | _ => .bvar 0}\"",
    "def OWN : Nat := by first | (open NAME in exact z) | exact 0",
    "def OWN : Nat := by first | exact (inferInstance : Val 7).v | exact 0",
    "theorem OWN : base 1 = 3 ∨ True := by first | (left; simp; done) | (right; trivial)",
    "def OWN : Nat := by first | exact NOTE | exact 0",
    "def OWN : Nat := by first | exact ({ y := 1 } : NAME).x | exact 0",
    "def OWN : Nat := by first | (have : ∀ [NAME Nat], Nat := NAME.x Nat; exact 1) | exact 2",
    "def OWN (n : Nat) : Nat := by first | exact (match n with | NAME m => m | _ => 0) | exact 1",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{isClass (← getEnv) `NAME} {Linter.isDeprecated (← getEnv) `NAME} {isExtern (← getEnv) `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{(← getEnv).contains `NAME} {(← getEnv).isNamespace `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{repr (← findDocString? (← getEnv) `NAME)} {(← findDeclarationRanges? `NAME).map (·.range.pos.line)}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `tags `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `sizes `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `likes `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `weighs `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `words `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `its `NAME}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{asks (← getEnv) `every `NAME}\"",
];

/// The directory that the project's library needs in some plans, and how many files can be in it.
const DATA: &str = "data";
const FILES: usize = 3;

/// A declaration that says what one of these files holds, and commands that ask for one, or for which there are. (Only the project's own modules have these: Lake knows nothing of the files where a package's
/// module asks for one.)
const DECLARES_A_FILE: &str =
    "def NAME : String := by first | exact include_str \"../data/FILE\" | exact \"none\"";
const ASKS_FOR_FILES: &[&str] = &[
    "#eval IO.FS.readFile \"data/FILE\"",
    "def OWN : String := by first | exact include_str \"../data/FILE\" | exact \"none\"\n#eval OWN",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{← System.FilePath.pathExists \"data/FILE\"}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{((← System.FilePath.readDir \"data\").map (·.fileName)).qsort (· < ·)}\"",
    "open Lean Elab Command in\nrun_cmd logInfo m!\"{((← System.FilePath.walkDir \"data\").map toString).qsort (· < ·)}\"",
];

/// Whether `says` is a declaration's.
fn declares(says: &str) -> bool {
    DECLARES.contains(&says) || says == DECLARES_A_FILE
}

/// The tables that a module below all others registers, [`TABLES_IN`], as a library of a user's does: how others put an entry there, and how they ask, for one name, for what one module has,
/// or for all. (The third import function gets every module's entries, the others none. A module that asks a table of its own ends its process, official Lean's too.)
const TABLES: &str = "open Lean
initialize tags : TagDeclarationExtension ← mkTagDeclarationExtension `tags
initialize sizes : MapDeclarationExtension Nat ← mkMapDeclarationExtension `sizes
initialize words : SimplePersistentEnvExtension Name (Array Name) ← registerSimplePersistentEnvExtension {
  name := `words, addEntryFn := Array.push, addImportedFn := fun es => es.flatten }
initialize likes : TagAttribute ← registerTagAttribute `likes \"likes\"
initialize weighs : ParametricAttribute Nat ← registerParametricAttribute {
  name := `weighs, descr := \"weighs\", getParam := fun _ stx => return stx[1][0].getId.toString.length }
def puts (table : Name) (n : Name) : Elab.Command.CommandElabM Unit := modifyEnv fun env =>
  match table with
  | `tags => tags.tag env n
  | `sizes => sizes.insert env n 3
  | `more => sizes.insert env n 4
  | _ => words.addEntry env n
def asks (env : Environment) (table : Name) (n : Name) : String :=
  match table with
  | `tags => toString (tags.isTagged env n)
  | `sizes => toString (sizes.find? env n)
  | `likes => toString (likes.hasTag env n)
  | `weighs => toString (weighs.getParam? env n)
  | `words => toString ((words.getState env).contains n)
  | `its => match env.getModuleIdxFor? n with
    | some i => toString (tags.getModuleEntries env i)
    | none => \"nobody has it\"
  | _ => toString ((tags.toEnvExtension.getState env).importedEntries.foldl (fun k es => k + es.size) 0)";

#[derive(Clone, PartialEq, Debug)]
struct Module {
    /// Those of the modules before it that it imports, each in its way.
    imports: Vec<(usize, &'static str)>,
    items: Vec<Item>,
    /// Which module's its function calls, and what that adds ([`DEEP`]).
    deep: (usize, usize),
    /// What its extension keeps from an import, if it has one: the place in [`KEEPS`], and whether that writes into a reference, too.
    keeps: Option<(usize, bool)>,
    /// It has a theorem whose proof fails.
    fails: bool,
}

struct Plan {
    /// How many of its modules are of the module system: the first ones, which import none of the others.
    in_system: usize,
    /// Where the modules of the two packages beside the project end, those of [`PACKAGES`]: at 0, both, where there are none.
    packages: [usize; 2],
    /// What each file of [`DATA`] holds, if it's there, where the project's library needs these.
    files: Option<[Option<usize>; FILES]>,
    /// What these held when a build began that they changed under.
    began: Vec<[Option<usize>; FILES]>,
    modules: Vec<Module>,
    /// What each was before its edits.
    before: Vec<Vec<Module>>,
    /// How many names of their own the commands have by now.
    own: usize,
}

/// Asks the extension `KEEPER` of a module that it imports, if that has one ([`KEPT`]).
const ASKS_A_KEEPER: &str = "open Lean Elab Command in
run_cmd logInfo m!\"{← KEEPER (← getEnv) `NAME}\"";

const TABLES_IN: &str = "P.T";

/// What an extension of a user's can keep from an import that asks later, or do at it: the type of its state, the state without an import, the one that it
/// gives at the import of `env`, and what `n` is by that state `s`.
const KEEPS: &[[&str; 4]] = &[
    ["ConstMap", "{}", "env.constants", "s.contains n"],
    [
        "ConstMap",
        "{}",
        "env.constants",
        "(s.find? n).map (·.type)",
    ],
    [
        "Option Environment",
        "none",
        "some env",
        "(s.bind (·.find? n)).map (·.type)",
    ],
    [
        "Option Environment",
        "none",
        "some env",
        "(s.bind (·.find? n)).bind (·.value? true)",
    ],
    [
        "Option Kernel.Environment",
        "none",
        "some env.toKernelEnv",
        "(s.bind (·.find? n)).map (·.type)",
    ],
    [
        "Name → Bool",
        "fun _ => false",
        "env.contains (skipRealize := false)",
        "s n",
    ],
    [
        "Thunk Nat",
        "Thunk.pure 0",
        "Thunk.mk fun _ => ((List.range 40).filter fun i => env.contains (.mkSimple s!\"n{i}\")).length",
        "s.get",
    ],
    [
        "Task Nat",
        ".pure 0",
        "Task.spawn fun _ => ((List.range 40).filter fun i => env.contains (.mkSimple s!\"n{i}\")).length",
        "s.get",
    ],
    ["Nat → Nat", "id", "fun i => deepK i + 1", "s 5"],
    ["Nat", "0", "deepK 5", "s"],
];

/// The extension of the module `K` that does so, with a function by which others ask. (What it writes at the import says the same as its state.)
const KEPT: &str = "open Lean in
initialize refK : IO.Ref String ← IO.mkRef \"nothing\"
#guard_msgs (drop error) in
open Lean in
initialize keptK : PersistentEnvExtension Nat Nat (List Nat × (TYPE)) ← registerPersistentEnvExtension {
  mkInitial := return ([], INITIAL)
  addImportedFn := fun _ => do
    let env := (← read).env
    WRITES
    return ([], AT_IMPORT)
  addEntryFn := fun s n => (n :: s.1, s.2)
  exportEntriesFn := fun s => s.1.toArray }
#guard_msgs (drop error) in
open Lean in
def askK (env : Environment) (n : Name) : IO String := do
  let s := (keptK.getState env).2
  return s!\"{ASKS} {← refK.get}\"";

/// The commands of what an item says: one, or that and another one behind it, which begins with `#`.
fn commands(says: &str) -> Vec<String> {
    match says.split_once("\n#") {
        Some((first, second)) => vec![first.to_string(), format!("#{second}")],
        None => vec![says.to_string()],
    }
}

/// The packages beside the project; the second one requires the first.
const PACKAGES: [&str; 2] = ["below", "between"];

/// The project's library, and its module that imports all.
const ALL: &str = "All";

const FIRST: &str =
    "class Val (n : Nat) where v : Nat\n@[irreducible] def base (n : Nat) : Nat := n + 2\n";

impl Plan {
    fn new(random: &mut Random) -> Plan {
        let many = 5 + random.below(4);
        let first = 1 + random.below(2);
        let mut plan = Plan {
            in_system: *random.pick(&[0, 0, 0, many, many, many - 1, many - 1, many - 2]),
            packages: match random.chance(2, 3) {
                true => [first, first + 1 + random.below(2)],
                false => [0, 0],
            },
            files: random.chance(1, 2).then_some([Some(1), Some(1), None]),
            began: Vec::new(),
            modules: Vec::new(),
            before: Vec::new(),
            own: 0,
        };
        // (the last ones have the same imports, mostly, and share what comes of these: the third one that makes an import is given it, and those behind it)
        let alike = random.chance(3, 4).then(|| many - 4);
        for k in 0..many {
            let mut imports: Vec<usize> = (0..k).filter(|_| random.chance(1, 3)).collect();
            if imports.is_empty() && k > 0 {
                imports.push(random.below(k));
            }
            let twin = alike.filter(|first| *first > 0 && *first < k);
            let twin = twin.filter(|t| (*t < plan.in_system) == (k < plan.in_system));
            let imports: Vec<(usize, &str)> = match twin {
                Some(twin) => plan.modules[twin].imports.clone(),
                None => {
                    let its = imports.into_iter().map(|i| (i, plan.way(random, k)));
                    its.collect()
                }
            };
            let keeps = (k >= plan.in_system && random.chance(2, 3))
                .then(|| (random.below(KEEPS.len()), random.chance(1, 4)));
            let items = (0..2 + random.below(5))
                .map(|_| plan.item(random, k))
                .collect();
            let deep = match imports.is_empty() {
                true => (0, 0),
                false => (random.pick(&imports).0, 0),
            };
            plan.modules.push(Module {
                imports,
                items,
                deep,
                keeps,
                fails: false,
            });
        }
        plan.before = plan.modules.iter().map(|m| vec![m.clone()]).collect();
        plan
    }

    /// How the module `k` imports another one.
    fn way(&self, random: &mut Random, k: usize) -> &'static str {
        match k < self.in_system {
            true => random.pick(&[
                "public import",
                "public import",
                "import",
                "import all",
                "public meta import",
            ]),
            false => "import",
        }
    }

    /// One for the module `k`: a declaration of one of its own names, or a command that asks for one of a module before it.
    fn item(&mut self, random: &mut Random, k: usize) -> Item {
        self.own += 1;
        let declares = random.chance(2, 5);
        let of = match declares {
            true if !random.chance(1, 30) => k,
            _ => random.below(k + 1),
        };
        Item {
            name: of * NAMES + random.below(NAMES),
            says: self.says(random, k, declares),
            own: self.own,
        }
    }

    /// What an item of the module `k` says.
    fn says(&self, random: &mut Random, k: usize, declares: bool) -> &'static str {
        let for_files = self.files.is_some() && k >= self.packages[1] && random.chance(1, 3);
        match (declares, for_files) {
            (true, true) => DECLARES_A_FILE,
            (true, false) => random.pick(DECLARES),
            (false, true) => random.pick(ASKS_FOR_FILES),
            (false, false) => random.pick(ASKS),
        }
    }

    /// The text of the module `k`.
    fn text(&self, k: usize) -> String {
        let Module {
            imports,
            items,
            deep: (calls, adds),
            keeps,
            fails,
        } = &self.modules[k];
        let mut lines = Vec::new();
        let is_module = k < self.in_system;
        if is_module {
            lines.extend([
                "module".to_string(),
                "public import Lean".to_string(),
                "public meta import Lean".to_string(),
            ]);
        } else {
            lines.push("import Lean".to_string());
        }
        let public = if is_module { "public " } else { "" };
        lines.push(format!("{public}import {TABLES_IN}"));
        lines.extend(imports.iter().map(|(i, way)| format!("{way} P.M{i}")));
        if is_module {
            lines.push("@[expose] public section".to_string());
        }
        if k == 0 {
            lines.push(FIRST.to_string());
        }
        let calls = match k {
            0 => "base".to_string(),
            _ => format!("deep{calls}"),
        };
        let its = [
            ("deepK", format!("deep{k}")),
            ("CALLS", calls.clone()),
            ("ADDS", adds.to_string()),
        ];
        lines.push(
            its.iter()
                .fold(DEEP.to_string(), |s, (from, to)| s.replace(from, to)),
        );
        if let Some((keeps, writes)) = keeps {
            let [state, initial, at_import, asks] = KEEPS[*keeps];
            let writes = match writes {
                true => {
                    "refK.set (toString ((List.range 40).filter fun i => env.contains (.mkSimple s!\"n{i}\")))"
                }
                false => "pure ()",
            };
            let its = [
                ("TYPE", state),
                ("INITIAL", initial),
                ("AT_IMPORT", at_import),
                ("WRITES", writes),
                ("ASKS", asks),
            ];
            let its = its
                .iter()
                .fold(KEPT.to_string(), |s, (from, to)| s.replace(from, to));
            let own = [
                ("refK", "ref"),
                ("keptK", "kept"),
                ("askK", "ask"),
                ("deepK", "deep"),
            ];
            let its = own
                .iter()
                .fold(its, |s, (from, to)| s.replace(from, &format!("{to}{k}")));
            lines.push(format!("#guard_msgs (drop error) in\n{its}"));
        }
        // (a name that the module has twice is an error, which no other module sees)
        let mut has = BTreeSet::new();
        for Item { name, says, own } in items {
            if declares(says) && !has.insert(*name) {
                continue;
            }
            // (one that imports nothing asks for one that it hasn't: to ask for its own ends its process, official Lean's too, and with it each build)
            let keeper = (imports.get(own % imports.len().max(1))).map_or(k + 1, |i| i.0);
            let of = [
                ("NAME", format!("n{name}")),
                ("NOTE", format!("note{name}")),
                ("FILE", format!("f{}", name % FILES)),
                ("CALLS", calls.clone()),
                ("KEEPER", format!("ask{keeper}")),
                ("OWN", format!("m{k}o{own}")),
            ];
            let says = of
                .iter()
                .fold(says.to_string(), |s, (from, to)| s.replace(from, to));
            for command in commands(&says) {
                lines.push(format!("#guard_msgs (drop error) in\n{command}"));
            }
        }
        if *fails {
            lines.push("theorem fails : 1 = 2 := rfl".to_string());
        }
        lines.join("\n") + "\n"
    }

    /// Changes something, and says what.
    fn edit(&mut self, random: &mut Random) -> String {
        // (one that fails is repaired soon)
        let fails = self.modules.iter().position(|m| m.fails);
        let k = match fails.filter(|_| random.chance(1, 3)) {
            Some(k) => {
                self.modules[k].fails = false;
                return format!("M{k} is repaired");
            }
            None => random.below(self.modules.len()),
        };
        let one = random.below(FILES);
        if let Some(files) = self.files.as_mut().filter(|_| random.chance(1, 4)) {
            files[one] = random.chance(3, 4).then(|| random.below(3));
            // (then one that it never was)
            if self.began.contains(files) {
                files[one] = Some(2 + self.began.len());
            }
            return match files[one] {
                Some(says) => format!("{DATA}/f{one} says {says}"),
                None => format!("{DATA}/f{one} is gone"),
            };
        }
        let was = self.modules[k].clone();
        let item = self.item(random, k);
        let way = self.way(random, k);
        let other = [true, false].map(|declares| self.says(random, k, declares));
        let m = &mut self.modules[k];
        let at = random.below(m.items.len());
        let what = match random.below(23) {
            0..5 if !m.items.is_empty() => {
                let says = &mut m.items[at].says;
                *says = other[usize::from(!declares(says))];
                "says something else"
            }
            5 | 6 => {
                m.items.insert(at, item);
                "has one more"
            }
            7 | 8 if !m.items.is_empty() => {
                m.items.remove(at);
                "has one less"
            }
            9 if !m.items.is_empty() => {
                let name = &mut m.items[at].name;
                *name = *name / NAMES * NAMES + random.below(NAMES);
                "has another name"
            }
            10 if k > 0 => {
                let i = random.below(k);
                m.imports.retain(|(j, _)| *j != i);
                m.imports.push((i, way));
                "imports one more, or in another way"
            }
            11 if m.imports.len() > 1 => {
                m.imports.remove(random.below(m.imports.len()));
                "imports one less"
            }
            12 => {
                m.fails = true;
                "fails"
            }
            // (the function of any module further down: whoever only imports that is given the same)
            13..19 => {
                let k = random.below(k + 1);
                let was = self.modules[k].clone();
                self.modules[k].deep.1 += 1 + random.below(3);
                self.before[k].push(was);
                return format!("M{k} has a function that says something else, which nobody sees");
            }
            _ => {
                *m = random.pick(&self.before[k]).clone();
                "is as it was before"
            }
        };
        self.before[k].push(was);
        format!("M{k} {what}")
    }

    /// An edit that's saved while a build runs.
    fn edit_during_a_build(&mut self, random: &mut Random) -> String {
        let was = self.files;
        let edit = self.edit(random);
        self.began.extend(was.filter(|_| was != self.files));
        edit
    }

    fn write(&self, dir: &Path) -> Result<(), String> {
        let put = |file: PathBuf, text: String| match std::fs::read_to_string(&file) {
            // (nobody saved it)
            Ok(there) if there == text => Ok(()),
            _ => std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display())),
        };
        let root: String = (0..self.modules.len())
            .map(|k| format!("import P.M{k}\n"))
            .collect();
        let is_module = self.in_system == self.modules.len();
        put(
            dir.join(format!("{ALL}.lean")),
            format!("{}{root}", if is_module { "module\n" } else { "" }),
        )?;
        let head = match self.in_system {
            0 => "import Lean\nsection",
            _ => "module\npublic import Lean\npublic meta import Lean\npublic meta section",
        };
        let tables = self.dir_of(dir, 0).join("P/T.lean");
        put(tables, format!("{head}\n{TABLES}\nend\n"))?;
        for (i, says) in self.files.iter().flatten().enumerate() {
            let file = dir.join(DATA).join(format!("f{i}"));
            match says {
                // (each says its own name: Lake's trace of a directory has what its files hold, and not what they're called, so one that gets another's name is no edit to stock Lake, either)
                Some(says) => put(file, format!("{i} says {says}\n"))?,
                None => match std::fs::remove_file(&file) {
                    Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                        return Err(format!("{}: {e}", file.display()));
                    }
                    _ => {}
                },
            }
        }
        (0..self.modules.len()).try_for_each(|k| {
            let file = self.dir_of(dir, k).join(format!("P/M{k}.lean"));
            put(file, self.text(k))
        })
    }

    /// The directory of the package that has the module `k`, in the project `dir`.
    fn dir_of(&self, dir: &Path, k: usize) -> PathBuf {
        let of = self.packages.iter().position(|end| k < *end);
        of.map_or_else(|| dir.to_owned(), |p| dir.join(PACKAGES[p]))
    }

    /// Makes the directories of the project in `dir` and of its packages.
    fn make_dirs(&self, dir: &Path) -> Result<(), String> {
        let sources = (0..self.modules.len()).map(|k| self.dir_of(dir, k).join("P"));
        let data = self.files.map(|_| dir.join(DATA));
        sources.chain(data).try_for_each(|to| {
            std::fs::create_dir_all(&to).map_err(|e| format!("{}: {e}", to.display()))
        })
    }

    /// Writes the lakefiles. `cache`: as in [`Package`]; `in_lean`: whether the project's has a script that builds it several times.
    fn write_lakefiles(
        &self,
        dir: &Path,
        cache: Option<bool>,
        in_lean: bool,
    ) -> Result<(), String> {
        let write = |file: PathBuf, text: String| {
            std::fs::write(&file, text).map_err(|e| format!("{}: {e}", file.display()))
        };
        let modules = |from: usize, to: usize| {
            let tables = (from == 0).then(|| TABLES_IN.to_string());
            tables
                .into_iter()
                .chain((from..to).map(|k| format!("P.M{k}")))
        };
        let [first, second] = self.packages;
        if second > 0 {
            let below = (PACKAGES[0], format!("../{}", PACKAGES[0]));
            for (p, (from, to), requires) in
                [(0, (0, first), vec![]), (1, (first, second), vec![below])]
            {
                let package = Package {
                    name: PACKAGES[p],
                    lib: &format!("Lib{}", PACKAGES[p]),
                    roots: &modules(from, to).collect::<Vec<_>>(),
                    requires: &requires,
                    cache,
                    needs: None,
                };
                write(
                    dir.join(PACKAGES[p]).join("lakefile.toml"),
                    package.lakefile(),
                )?;
            }
        }
        let roots: Vec<String> = modules(second, self.modules.len())
            .chain([ALL.to_string()])
            .collect();
        let requires = PACKAGES.map(|p| (p, p.to_string()));
        let project = Package {
            name: "p",
            lib: ALL,
            roots: &roots,
            requires: if second > 0 { &requires } else { &[] },
            cache,
            needs: self.files.map(|_| DATA),
        };
        match in_lean {
            true => write(dir.join("lakefile.lean"), lakefile_in_lean(&project)),
            false => write(dir.join("lakefile.toml"), project.lakefile()),
        }
    }
}

/// What came of a plan: how many builds were compared, how many modules stayed there though one below them changed, and how many builds failed.
#[derive(Default)]
struct Came {
    compared: usize,
    stayed: usize,
    failed: usize,
    /// How many builds stock Lean made, too, for a process of slean's had ended without a function's code.
    by_both: usize,
}

/// Goes through the plan `of` in `dir`; an error where a build leaves something else than one from nothing.
fn run(
    of: (u64, u64),
    steps: usize,
    [slean, stock]: [&Path; 2],
    dir: &Path,
) -> Result<Came, String> {
    let random = &mut Random::of_case(of.0, of.1);
    let mut plan = Plan::new(random);
    let with_cache = random.chance(1, 3).then(|| random.chance(1, 2));
    plan.make_dirs(dir)?;
    let has_script = random.chance(1, 2);
    plan.write_lakefiles(dir, with_cache, has_script)?;
    // (after which build which packages' modules go into one pack, as an install leaves them)
    let (mut installs, after) = match plan.packages[1] {
        0 => (Vec::new(), 0),
        _ => {
            let which: &[&[&str]] = &[
                &PACKAGES[1..],
                &PACKAGES[1..],
                &PACKAGES[1..],
                &PACKAGES[..1],
                &PACKAGES,
            ];
            (random.pick(which).to_vec(), random.below(4))
        }
    };
    let mut installed: Vec<&str> = Vec::new();
    let modules: Vec<String> = (0..plan.modules.len())
        .map(|k| format!("P/M{k}"))
        .chain([ALL.to_string()])
        .collect();
    let cache = |name: &str| with_cache.map(|_| dir.join(name));
    let build = &|what: &str, its: &str| Build::run(slean, dir, what, cache(its));
    let mut came = Came::default();
    let mut said = Vec::new();
    let mut left = BTreeSet::new();
    let stock_builds = random.chance(1, 3);
    let mut by_stock = false;
    for step in 0..=steps {
        let built = (plan.modules.clone(), plan.files);
        if step > 0 {
            (0..1 + random.below(3)).for_each(|_| said.push(plan.edit(random)));
        }
        plan.write(dir)?;
        if stock_builds && step > 0 && random.chance(1, 3) {
            // (all, or one module: those above it are left as they were)
            let of = match random.chance(1, 2) {
                true => format!("P.M{}", random.below(plan.modules.len())),
                false => ALL.to_string(),
            };
            Build::run_of(stock, dir, &format!("{step}.stock"), cache("cache"), &of)?;
            by_stock = true;
            said.push(format!("stock Lake builds {of}"));
            match random.below(3) {
                0 => {}
                1 => said.push(plan.edit(random)),
                _ => {
                    (plan.modules, plan.files) = built;
                    said.push("all is as slean built it last".to_string());
                }
            }
            plan.write(dir)?;
        }
        // (a build of so small a project takes about a second)
        let moment = Duration::from_millis(random.below(1200));
        let mut in_one_process = false;
        match random.below(9) {
            0 if step > 0 => {
                left.extend(Build::stopped(slean, dir, cache("cache"), moment)?);
                said.push(format!("a build is stopped after {moment:?}"));
            }
            two @ (1 | 2) if step > 0 => {
                let later = Duration::from_millis(random.below(600));
                let running = slean_base::sync::scope(|s| {
                    let begin = |what: &str| {
                        let what = format!("{step}.{what}");
                        s.spawn(move || build(&what, "cache"))
                    };
                    let mut running = vec![begin("during")];
                    std::thread::sleep(moment);
                    let edit = plan.edit_during_a_build(random);
                    said.push(format!("{moment:?} after a build began: {edit}"));
                    let written = plan.write(dir);
                    if two == 2 {
                        std::thread::sleep(later);
                        said.push(format!("{later:?} after that another build begins"));
                        running.push(begin("beside"));
                    }
                    let ran = running.into_iter().map(|b| b.join());
                    let ran = ran.map(|b| b.unwrap_or_else(|_| Err("a panic".to_string())));
                    written.and(ran.collect::<Result<Vec<_>, _>>())
                });
                running?;
            }
            3 | 4 if step > 0 => in_one_process = has_script,
            _ => {}
        }
        let its = format!("{step}.its");
        let its = if in_one_process {
            for each in ["one", "two"] {
                if each == "two" {
                    said.push(format!("in the same process: {}", plan.edit(random)));
                }
                let to = dir.join(each);
                let _ = std::fs::remove_dir_all(&to);
                plan.make_dirs(&to)?;
                plan.write(&to)?;
            }
            said.push(format!("build {step}, the second one of a process"));
            Build::run_each(slean, dir, &its, cache("cache"), &["one", "two"])?
        } else {
            said.push(format!("build {step}"));
            build(&its, "cache")?
        };
        let moved = |from: &str, to: &str| {
            let of = |package: PathBuf| match std::fs::rename(package.join(from), package.join(to))
            {
                // (nothing of it was built)
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                moved => moved.map_err(|e| format!("{}: {e}", package.display())),
            };
            [dir.to_owned()]
                .into_iter()
                .chain(beside(dir))
                .try_for_each(of)
        };
        moved(".lake", "lake-aside")?;
        let forget = || {
            moved(".lake", "lake-new")?;
            for package in [dir.to_owned()].into_iter().chain(beside(dir)) {
                let _ = std::fs::remove_dir_all(package.join("lake-new"));
            }
            let _ = std::fs::remove_dir_all(dir.join("new-cache"));
            Ok::<_, String>(())
        };
        let mut new = build(&format!("{step}.new"), "new-cache")?;
        forget()?;
        if new.said.contains(HAS_NO_CODE) {
            let stocks = Build::run(stock, dir, &format!("{step}.stock-new"), cache("new-cache"))?;
            forget()?;
            came.by_both += 1;
            if let Some(how) = new.says_otherwise(&stocks, false) {
                return Err(format!(
                    "a process ends without a function's code in build {step} from nothing, and stock Lean's isn't the same (`from nothing` is that one here): {how}\n  {}",
                    said.join("\n  ")
                ));
            }
        }
        moved("lake-aside", ".lake")?;
        let mut its = its.without(&left);
        for package in &installed {
            its.over_a_pack(&mut new, package);
        }
        let how = match by_stock {
            true => its.says_otherwise(&new, with_cache.is_some()),
            false => its.differs(&new, &modules, true),
        };
        if let Some(how) = how {
            return Err(format!("{how}, in build {step}\n  {}", said.join("\n  ")));
        }
        if step >= after && its.built {
            for package in installs.drain(..) {
                crate::pack_package::gather(&dir.join(package).join(".lake/build"), package)?;
                said.push(format!("{package}'s modules are in one pack from here on"));
                installed.push(package);
            }
        }
        came.compared += 1;
        came.stayed += its.why.lines().filter(|l| l.ends_with(": stays")).count();
        came.failed += usize::from(!its.built);
    }
    Ok(came)
}

/// spec 004 FR93: what these plans ask, by a digest: each one's project as it begins, and so many edits of it by the plan's own numbers. (A run draws other things
/// between its edits, so its own are others. But where these are the same, what a project says and what an edit can be is the same, and it doesn't go by how the
/// run ended.)
fn asked(seed: u64, which: &[u64], steps: usize) -> H {
    // (since [`Plan::began`] a run asks something else with the same numbers)
    let mut key = KeyBuilder::new("skip-plans-2");
    key.u64(steps as u64);
    for i in which {
        let random = &mut Random::of_case(seed, *i);
        let mut plan = Plan::new(random);
        for _ in 0..=steps {
            for k in 0..plan.modules.len() {
                key.str(&plan.text(k));
            }
            for says in plan.files.iter().flatten() {
                key.u64(says.map_or(0, |says| 1 + says as u64));
            }
            plan.edit(random);
        }
    }
    key.finish()
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "toolchain",
        "stock",
        "other",
        "seed",
        "plans",
        "steps",
        "only",
        "jobs",
    ];
    let args = Args::parse(args, &known)?;
    args.check(&known)?;
    let root = repo_root();
    let number = |name: &str, other: u64| {
        let given = args
            .value(name)
            .map(|v| v.parse().map_err(|e| format!("--{name}: {e}")));
        given.transpose().map(|n| n.unwrap_or(other))
    };
    let slean = args
        .value("toolchain")
        .map_or_else(|| root.join("target/slean-toolchain"), PathBuf::from);
    let slean = std::path::absolute(&slean).map_err(|e| format!("{}: {e}", slean.display()))?;
    let another = match args.value("other") {
        Some(other) => PathBuf::from(other),
        None => crate::util::stock_dir(args.value("stock"))?,
    };
    let stock = std::path::absolute(&another).map_err(|e| format!("{}: {e}", another.display()))?;
    let (seed, plans, steps) = (
        number("seed", 1)?,
        number("plans", 200)?,
        number("steps", 12)? as usize,
    );
    let which: Vec<u64> = match args.value("only") {
        Some(_) => vec![number("only", 0)?],
        None => (0..plans).collect(),
    };
    let out = root.join("target/skip-plans");
    let _ = std::fs::remove_dir_all(&out);
    let jobs = crate::util::jobs(&args, 1 << 29);
    let came = par_map(&which, jobs, |i| {
        let dir = out.join(i.to_string());
        let came = run((seed, *i), steps, [&slean, &stock], &dir);
        // (a plan that went well needs no directory)
        if came.is_ok() && which.len() > 1 {
            let _ = std::fs::remove_dir_all(&dir);
        }
        came.map_err(|e| {
            format!("plan {i} (target/skip-plans/{i}, `--seed {seed} --only {i}`): {e}")
        })
    });
    let mut all = Came::default();
    let mut bad = Vec::new();
    let mut said = Cases::new(asked(seed, &which, steps));
    for (i, came) in which.iter().zip(came) {
        match came {
            Ok(Came {
                compared,
                stayed,
                failed,
                by_both,
            }) => {
                all.compared += compared;
                all.stayed += stayed;
                all.failed += failed;
                all.by_both += by_both;
            }
            Err(e) => {
                said.wrong.insert(format!("plan {i}"));
                bad.push(e);
            }
        }
    }
    println!("{}", said.line());
    println!(
        "skip-plans: {} plans, {} builds compared, {} of them failed; {} times a module stayed above one that changed; {} ended without a function's code, as stock Lean's",
        which.len(),
        all.compared,
        all.failed,
        all.stayed,
        all.by_both
    );
    if bad.is_empty() && which.len() > 10 && all.stayed == 0 {
        return Err("skip-plans: no module stayed, so it shows nothing".to_string());
    }
    match bad.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "skip-plans: {} wrong:\n{}",
            bad.len(),
            bad.join("\n")
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR34: a seed's plans are the same each time, and their edits change something. No module has a name twice.
    #[test]
    fn a_plan_is_its_seed_s() {
        let texts = |seed: u64| -> Vec<String> {
            let mut random = Random::new(seed);
            let mut plan = Plan::new(&mut random);
            let all = |plan: &Plan| {
                (0..plan.modules.len())
                    .map(|k| plan.text(k))
                    .chain([format!("{:?}", plan.files)])
                    .collect::<Vec<_>>()
                    .join("--\n")
            };
            let mut texts = vec![all(&plan)];
            for _ in 0..30 {
                plan.edit(&mut random);
                texts.push(all(&plan));
            }
            texts
        };
        assert_eq!(texts(5), texts(5));
        let differ = |texts: &[String]| texts.windows(2).filter(|w| w[0] != w[1]).count();
        assert!((0..20).all(|seed| differ(&texts(seed)) > 10));
        let twice = |text: &str| {
            let defs = text.lines().filter_map(|l| l.strip_prefix("def n"));
            let mut names = BTreeSet::new();
            defs.filter_map(|l| l.split([' ', '.']).next())
                .any(|n| !names.insert(n.to_string()))
        };
        assert!(
            (0..20)
                .flat_map(texts)
                .all(|all| !all.split("--\n").any(twice))
        );
    }

    /// spec 043 FR34: the files never are again as they were when a build began that one of them changed under. Without such a build they come to be so.
    #[test]
    fn the_files_dont_go_back_under_a_build() {
        let comes_back = |during: bool| {
            (0..40).any(|seed| {
                let mut random = Random::new(seed);
                let mut plan = Plan::new(&mut random);
                let mut began = BTreeSet::new();
                (0..200).any(|i| {
                    let was = plan.files;
                    match during && i % 3 == 0 {
                        true => plan.edit_during_a_build(&mut random),
                        false => plan.edit(&mut random),
                    };
                    let changed = plan.files != was;
                    let back = changed && began.contains(&plan.files);
                    began.extend((changed && i % 3 == 0).then_some(was));
                    back
                })
            })
        };
        assert!(comes_back(false));
        assert!(!comes_back(true));
    }

    /// spec 004 FR93: a run says what it asked: the same for the same numbers, and something else for others, or for fewer steps or plans.
    #[test]
    fn a_run_says_what_it_asked() {
        let it = asked(5, &[0, 1], 3);
        assert_eq!(asked(5, &[0, 1], 3), it);
        for other in [
            asked(6, &[0, 1], 3),
            asked(5, &[0, 2], 3),
            asked(5, &[0], 3),
            asked(5, &[0, 1], 2),
        ] {
            assert_ne!(other, it);
        }
    }
}
