//! A program imports a module again that was built again since, with other initializers (spec 015 FR101). On slean's
//! toolchain.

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
    try
      if line == "free" then
        let some env := envs.back? | throw <| IO.userError "no import"
        envs := envs.pop
        env.freeRegions
        IO.println "freed"
      else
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
        let mut lean = Command::new(self.toolchain.join("bin/lean"));
        lean.current_dir(&self.dir)
            .env("LEAN_PATH", &self.dir)
            .env("LEAN_SYSROOT", &self.toolchain);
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
