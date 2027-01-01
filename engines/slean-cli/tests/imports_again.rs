//! A program imports a module again that was built again since, with other initializers (spec 015 FR101); and a file whose own
//! program has extensions registered goes on (spec 011 FR30). On slean's toolchain.

use std::io::{BufRead, BufReader, Lines, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// Imports the modules that each line of the input names, and says what their constants are, or why it can't import them;
/// at `again`, what the first import's are; and at `free`, it frees the last import.
const PROGRAM: &str = r#"
import Lean
open Lean

unsafe def told (env : Environment) : IO String := do
  let mut all := []
  for n in [`count, `mark] do
    if env.contains n then
      all := all ++ [s!"{n} {← IO.ofExcept (env.evalConst Nat {} n)}"]
  for n in [`own, `listed] do
    if env.contains n then
      let r ← IO.ofExcept (env.evalConst (IO.Ref (Array Nat)) {} n)
      all := all ++ [s!"{n} {← r.get}"]
  if env.contains `it.depth then
    let o ← IO.ofExcept (env.evalConst (Lean.Option Nat) {} `it.depth)
    all := all ++ [s!"depth {o.defValue}"]
  return ", ".intercalate all

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  let mut envs := #[]
  repeat
    let line := (← (← IO.getStdin).getLine).trimAsciiEnd.toString
    if line.isEmpty then break
    -- (outside of the `try`, which would keep `envs` as it was, with this one in it, until the import is freed, and let it go then)
    if line == "free" then
      let some env := envs.back? | throw <| IO.userError "no import"
      envs := envs.pop
      env.freeRegions
      IO.println "freed"
      (← IO.getStdout).flush
      continue
    try
      if line != "again" then
        enableInitializersExecution
        let imports := (line.splitOn " ").toArray.map fun m => { module := m.toName : Import }
        envs := envs.push (← importModules imports {} (loadExts := true))
      let some env := if line == "again" then envs[0]? else envs.back? | throw <| IO.userError "no import"
      IO.println (← told env)
    catch e => IO.println s!"no: {e}"
    (← IO.getStdout).flush
"#;

/// A directory for modules, with the program ([`PROGRAM`]), and slean's toolchain.
struct Workspace {
    toolchain: PathBuf,
    dir: PathBuf,
}

impl Workspace {
    fn new(test: &str) -> Option<Workspace> {
        let toolchain = slean_test_env::slean_toolchain()?;
        let name = format!("slean-imports-again-{test}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("Program.lean"), PROGRAM).unwrap();
        Some(Workspace { toolchain, dir })
    }

    fn lean(&self) -> Command {
        let mut lean = slean_test_env::slean_tool(&self.toolchain, "lean");
        lean.current_dir(&self.dir).env("LEAN_PATH", &self.dir);
        lean
    }

    /// Builds a module of the text `text`: its file is `olean`.
    fn build(&self, olean: &str, text: &str) -> PathBuf {
        std::fs::write(self.dir.join("Text.lean"), text).unwrap();
        let out = self
            .lean()
            .args(["-o", olean, "Text.lean"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{text}: {out:?}");
        self.dir.join(olean)
    }

    /// Starts the program.
    fn run(&self) -> Program {
        let mut program = self.lean();
        program.args(["--run", "Program.lean"]);
        program.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = program.spawn().unwrap();
        Program {
            asked: child.stdin.take().unwrap(),
            answers: BufReader::new(child.stdout.take().unwrap()).lines(),
            child,
        }
    }
}

struct Program {
    asked: ChildStdin,
    answers: Lines<BufReader<ChildStdout>>,
    child: Child,
}

impl Program {
    fn ask(&mut self, line: &str) -> String {
        writeln!(self.asked, "{line}").unwrap();
        match self.answers.next() {
            Some(answer) => answer.unwrap(),
            None => panic!("{line}: {}", self.child.wait().unwrap()),
        }
    }

    fn end(mut self) {
        drop(self.asked);
        assert_eq!(self.child.wait().unwrap().code(), Some(0));
    }
}

/// What the modules' initializers give.
#[derive(Clone, Copy)]
struct Given {
    /// `count`, whose initializer makes that many references for a moment.
    count: u32,
    /// What the lists `own` and `listed` begin with.
    first: &'static str,
    mark: u8,
    /// The default value of the option `it.depth`.
    depth: u8,
}

/// spec 015 FR101: a module that was built again while the program runs is imported with what its new initializers give, but
/// not where the process can't have what a new one would: another module's initializer wrote into the reference that the old
/// one made, and ran already; or the old one wrote into another's, which would have it twice; or the edit is undone, and what
/// the first one registered was replaced since. The error says so, and the environments that the program has stay as they
/// were.
#[test]
fn an_import_that_would_be_wrong_is_an_error() {
    let Some(workspace) = Workspace::new("error") else {
        return;
    };
    let make = |given: Given, more: &str| {
        let Given {
            count,
            first,
            mark,
            depth,
        } = given;
        let lists = format!(
            "initialize count : Nat ← return (← (Array.range {count}).mapM (IO.mkRef ·)).size\n\
             initialize own : IO.Ref (Array Nat) ← IO.mkRef {first}\n\
             initialize listed : IO.Ref (Array Nat) ← IO.mkRef {first}\n{more}"
        );
        let marks = format!(
            "import Lists\ninitialize mark : Nat ← do own.modify (·.push 9); return {mark}\n"
        );
        let option =
            format!("import Lean\nregister_option it.depth : Nat := {{ defValue := {depth} }}\n");
        workspace.build("Lists.olean", &lists);
        workspace.build(
            "Adds.olean",
            "import Lists\ninitialize listed.modify (·.push 1)\n",
        );
        workspace.build("Marks.olean", &marks);
        workspace.build("Depth.olean", &option);
    };
    let no = |module, constant, it, why| {
        format!(
            "no: module '{module}' was built again since this process imported it, with {it} initializer for '{constant}', \
             and {why}: a new process can import it"
        )
    };
    let given = Given {
        count: 300,
        first: "#[]",
        mark: 1,
        depth: 4,
    };
    make(given, "");
    let mut program = workspace.run();
    let first = "count 300, mark 1, own #[9], listed #[1]";
    assert_eq!(program.ask("Adds Marks"), first);
    assert_eq!(program.ask("Depth"), "depth 4");

    // The initializers as they were, beside another definition: the references that are there.
    make(Given { depth: 5, ..given }, "def more : Nat := 2\n");
    assert_eq!(program.ask("Adds Marks"), first);
    assert_eq!(program.ask("Depth"), "depth 5");

    // One that made references for a moment, whose memory others' can have, which were written into.
    make(
        Given {
            count: 400,
            ..given
        },
        "",
    );
    let other = "count 400, mark 1, own #[9], listed #[1]";
    assert_eq!(program.ask("Adds Marks"), other);

    make(Given { mark: 2, ..given }, "");
    let why = "the one before has changed what another one made";
    assert_eq!(
        program.ask("Adds Marks"),
        no("Marks", "mark", "another", why)
    );
    let why = "what that one registered was replaced since";
    assert_eq!(
        program.ask("Depth"),
        no("Depth", "it.depth", "its first", why)
    );

    make(
        Given {
            first: "#[0]",
            ..given
        },
        "",
    );
    let why = "others have changed what the one before made";
    assert_eq!(program.ask("Adds"), no("Lists", "own", "another", why));
    assert_eq!(program.ask("again"), first);

    program.end();
    std::fs::remove_dir_all(&workspace.dir).unwrap();
}

/// spec 015 FR101, spec 044 FR17: what an extension's function writes at the import into the reference of another module's initializer is no reason against importing
/// that module again, built again with another one: the function runs at each import, and writes into the new one.
#[test]
fn what_an_extension_writes_at_each_import_comes_again() {
    let Some(workspace) = Workspace::new("each-time") else {
        return;
    };
    let lists = |first: &str| {
        let own = format!("initialize own : IO.Ref (Array Nat) ← IO.mkRef {first}\n");
        workspace.build("Lists.olean", &own);
    };
    lists("#[]");
    let writes = "import Lean\nimport Lists\nopen Lean\n\
                  initialize ext : PersistentEnvExtension Nat Nat Nat ← registerPersistentEnvExtension {\n  \
                  mkInitial := return 0\n  \
                  addImportedFn := fun _ => do own.modify (·.push 5); return 0\n  \
                  addEntryFn := fun s _ => s\n  \
                  exportEntriesFn := fun _ => #[] }\n";
    workspace.build("Writes.olean", writes);
    let mut program = workspace.run();
    assert_eq!(program.ask("Writes"), "own #[5]");
    lists("#[0]");
    assert_eq!(program.ask("Writes"), "own #[0, 5]");
    program.end();
    std::fs::remove_dir_all(&workspace.dir).unwrap();
}

/// spec 015 FR101, spec 003 FR17: whether an initializer is the one that ran before isn't asked of an import that the program
/// has freed, over whose files it may have written since: here a shorter one, so that what the first one said of its
/// initializers lies past its end.
#[test]
fn an_import_reads_nothing_of_one_that_was_freed() {
    let Some(workspace) = Workspace::new("freed") else {
        return;
    };
    let lists = |first: &str| format!("initialize own : IO.Ref (Array Nat) ← IO.mkRef {first}\n");
    let many: String = (0..300)
        .map(|i| format!("def d{i} : Nat := {i}\n"))
        .collect();
    let file = workspace.build("Lists.olean", &(many + &lists("#[]")));
    let mut program = workspace.run();
    assert_eq!(program.ask("Lists"), "own #[]");
    assert_eq!(program.ask("free"), "freed");
    let next = workspace.build("Next.olean", &lists("#[0]"));
    let size = |file| std::fs::metadata(file).unwrap().len();
    assert!(size(&next) < size(&file) / 4);
    std::fs::copy(next, file).unwrap();
    assert_eq!(program.ask("Lists"), "own #[0]");

    program.end();
    std::fs::remove_dir_all(&workspace.dir).unwrap();
}

/// A module that registers an extension of each kind.
const REGISTERS: &str = r#"
import Lean
open Lean
initialize plain : EnvExtension Nat ← registerEnvExtension (pure 7)
initialize byName : MapDeclarationExtension Nat ← mkMapDeclarationExtension
initialize simple : SimplePersistentEnvExtension Nat Nat ←
  registerSimplePersistentEnvExtension { addEntryFn := (· + ·), addImportedFn := fun es => 1000 + es.size }
initialize replayed : EnvExtension (List Name) ← registerEnvExtension (pure []) (replay? := some fun _ new _ s => new ++ s)
"#;

/// Another module that does, with other types of states.
const ANOTHER: &str = r#"
import Lean
open Lean
initialize another : MapDeclarationExtension String ← mkMapDeclarationExtension
initialize strings : EnvExtension (Array String) ←
  registerEnvExtension (pure #["a", "b"]) (replay? := some fun _ new _ s => s ++ new)
"#;

/// What [`GOES_ON`] does where its program is to register the module's extensions, or do nothing.
const PROGRAM_OF_FILE: &str = "  pure ()";

/// A file that asks for equations and induction principles, runs a program, asks for them and for others, of the same
/// functions, of an import's and of new ones, and does so once more.
const GOES_ON: &str = r#"
import Lean
open Lean Elab Command Meta
def f : Nat → Nat | 0 => 0 | n+1 => f n + 1
def g : List Nat → Nat | [] => 0 | a :: l => g l + a
mutual
inductive T | leaf | node (l : L)
inductive L | nil | cons (t : T) (l : L)
end
mutual
def T.size : T → Nat | .leaf => 1 | .node l => l.size
def L.size : L → Nat | .nil => 0 | .cons t l => t.size + l.size
end
#check f.eq_1
#check @g.induct
#check T.size.eq_1
#check @List.map.induct
theorem before : f 2 = 2 := by simp [f]
unsafe def program : IO Unit := do
  pure ()
#eval program
#check f.eq_1
#check f.eq_2
#check @f.induct
#check g.eq_def
#check L.size.eq_2
#check @T.size.mutual_induct
#check @List.map.induct
#check @List.filterMap.induct
theorem after : f 2 = 2 ∧ g [1, 2] = 3 ∧ (T.node (.cons .leaf .nil)).size = 1 := by simp [f, g, T.size, L.size]
theorem own (l : List Nat) : g l = l.sum := by
  induction l using g.induct with
  | case1 => simp [g]
  | case2 a l ih => simp [g, ih, Nat.add_comm]
def h : Nat → Nat | 0 => f 1 | n+1 => h n + g [n]
#check h.eq_2
#eval program
#check @h.induct
#check @f.fun_cases
theorem last (n : Nat) : f n = n := by fun_induction f <;> simp_all
def k : Nat → Nat | 0 => h 1 | n+1 => k n
#check k.eq_1
#print axioms own
run_cmd
  let own := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (!·.isInternal)
  logInfo m!"{own.toArray.qsort Name.lt}"
"#;

/// A module that imports [`GOES_ON`]'s.
const USES_IT: &str = "import GoesOn\n#check f.eq_2\n#check @g.induct\nexample : f 3 + k 0 = 4 := by simp [f, k, h, g]\n#print axioms after\n";

/// What `lean` says of the file `args` names, all of it.
fn said_of(mut lean: Command, args: &[&str]) -> String {
    let out = lean.args(args).output().unwrap();
    let said = [out.stdout, out.stderr].map(|b| String::from_utf8(b).unwrap());
    assert!(
        out.status.success(),
        "{args:?}: {}\n{}",
        out.status,
        said.concat()
    );
    said.concat()
}

/// spec 011 FR30: a file whose program imports a module with extensions, or loads it as a library, goes on as if it hadn't:
/// what's worked out for its constants and for an import's is what stock Lean works out in the file without that, whichever
/// came first; the module that it makes is as good to import; and a run that goes on from its snapshot says the same, also
/// where another module's extensions come first by then, and so have those places. (Stock Lean panics two hundred times in this
/// file, then crashes.)
#[test]
fn a_file_goes_on_after_its_program_registers_extensions() {
    let Some(w) = Workspace::new("goes-on") else {
        return;
    };
    let Some(stock) = slean_test_env::stock_lean() else {
        return;
    };
    let stock_dir = w.dir.join("stock");
    std::fs::create_dir_all(&stock_dir).unwrap();
    let stock_lean = || {
        let mut lean = Command::new(stock.join("bin/lean"));
        lean.current_dir(&stock_dir).env("LEAN_PATH", &stock_dir);
        lean.env_remove("LEAN_SYSROOT");
        lean
    };
    let write = |dir: &std::path::Path, name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
    };
    write(&stock_dir, "GoesOn.lean", GOES_ON);
    write(&stock_dir, "Uses.lean", USES_IT);
    let expected = said_of(stock_lean(), &["-o", "GoesOn.olean", "GoesOn.lean"]);
    let used = said_of(stock_lean(), &["Uses.lean"]);

    w.build("Another.olean", ANOTHER);
    w.build("Registers.olean", REGISTERS);
    said_of(w.lean(), &["-c", "Registers.c", "Text.lean"]);
    let mut library = Command::new(w.toolchain.join("bin/leanc"));
    library.args([
        "-shared",
        "-DLEAN_EXPORTING",
        "-o",
        "Registers.so",
        "Registers.c",
    ]);
    assert!(library.current_dir(&w.dir).status().unwrap().success());
    write(&w.dir, "Uses.lean", USES_IT);
    let by_import = "  enableInitializersExecution\n  \
        let _ ← importModules #[{ module := `Registers }] {} (leakEnv := true) (loadExts := true)";
    // (the name of the C file's module; the second time the library's initializer has run already)
    let by_library = "  withImporting <| loadPlugin \"Registers.so\" (some \"initialize_Text\")";
    for program in [by_import, by_library] {
        assert_eq!(GOES_ON.matches(PROGRAM_OF_FILE).count(), 1);
        let text = GOES_ON.replace(PROGRAM_OF_FILE, program);
        write(&w.dir, "GoesOn.lean", &text);
        let said = said_of(w.lean(), &["-o", "GoesOn.olean", "GoesOn.lean"]);
        assert_eq!(said, expected, "{program}");
        assert_eq!(said_of(w.lean(), &["Uses.lean"]), used, "{program}");
        let saves = ["--incr-save=snapshot", "--incr-header-save=header"];
        said_of(w.lean(), &[saves[0], saves[1], "GoesOn.lean"]);
        let edited = text.replace("theorem last ", "theorem last' ").replace(
            "#[{ module := `Registers }]",
            "#[{ module := `Another }, { module := `Registers }]",
        );
        write(&w.dir, "GoesOn.lean", &edited);
        for load in ["--incr-load=snapshot", "--incr-load=header"] {
            let said = said_of(w.lean(), &[load, "GoesOn.lean"]);
            let expected = expected.replace(" last,", " last',");
            assert_eq!(said, expected, "{program} {load}");
        }
    }
}

/// spec 011 FR30: where a state can't be made for a file's environment, the file goes on, and its later commands neither make
/// the states before it again nor try that one: they were made once for the import, and once for the file. Of the second time
/// nobody hears anything, as stock Lean makes them for the import alone.
#[test]
fn a_state_that_cannot_be_made_is_tried_once() {
    let Some(w) = Workspace::new("throws") else {
        return;
    };
    let module = r#"
import Lean
open Lean
def makes (s : String) : IO Unit := do
  IO.println s!"out: {s}"
  IO.eprintln s!"err: {s}"
  (← IO.FS.Handle.mk "made" .append).putStrLn s
initialize first : EnvExtension Nat ← registerEnvExtension (do makes "first"; return 7)
initialize second : EnvExtension Nat ← registerEnvExtension (do makes "second"; throw (.userError "no state today"))
initialize third : EnvExtension Nat ← registerEnvExtension (do makes "third"; return 9)
"#;
    w.build("Throws.olean", module);
    let file = r#"
import Lean
open Lean
unsafe def program : IO Unit := do
  enableInitializersExecution
  try let _ ← importModules #[{ module := `Throws }] {} (leakEnv := true) (loadExts := true)
  catch e => IO.println s!"throws {e}"
#eval program
def f : Nat → Nat | 0 => 0 | n+1 => f n + 1
#check f.eq_1
theorem t : f 2 = 2 := by simp [f]
#eval f 3
"#;
    std::fs::write(w.dir.join("File.lean"), file).unwrap();
    let said = said_of(w.lean(), &["File.lean"]);
    let expected = "out: first\nerr: first\nout: second\nerr: second\nthrows no state today\nf.eq_1 : f 0 = 0\n3\n";
    assert_eq!(said, expected);
    let made = std::fs::read_to_string(w.dir.join("made")).unwrap();
    assert_eq!(made, "first\nsecond\n".repeat(2));
}
