//! spec 010 FR103: a recursion that uses up the stack ends a process of slean's as it ends one of stock Lean's. On slean's toolchain.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `f` never comes back; `main` calls it in one of the ways that its argument names.
const FILE: &str = r#"
partial def f (n : Nat) : Nat := 1 + f (n + 1)
partial def g (n : Nat) : Nat := ([n, n + 1].map fun x => g (x + 1)).foldl (· + ·) 0

def main (args : List String) : IO Unit := do
  IO.print "begins"
  match args with
  | ["alone"] => IO.println s!"{f 0}"
  | ["through a closure"] => IO.println s!"{g 0}"
  | ["with a handler"] => try IO.println s!"{f 0}" catch e => IO.println s!"caught {e}" finally IO.println "finally"
  | ["with a file", file] =>
    let h ← IO.FS.Handle.mk file .write
    h.putStr "written"
    IO.println s!"{f 0}"
    h.putStr "never"
  | ["in a task"] => IO.println s!"{(Task.spawn fun _ => f 0).get}"
  | _ => IO.println s!"{args.length}"
"#;

/// What's said where a stack has run over in code that isn't interpreted.
const OVER: &str = "Stack overflow detected. Aborting.";

/// How a run ends: its exit code ([`slean_test_env::ABORTED`] where it aborts), all that it prints, and the first line that it says of errors.
fn ends(mut lean: Command) -> (Option<i32>, String, String) {
    let out = lean.output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    let first = said.lines().find(|l| !l.is_empty()).unwrap_or_default();
    let printed = String::from_utf8_lossy(&out.stdout).into_owned();
    (out.status.code(), printed, first.to_string())
}

/// spec 010 FR103: whether slean interprets the function that never comes back or has compiled it just in time, the process says what stock
/// Lean's says, in its first line, with its exit code, and what the program had written is there, in its files too. No handler of the
/// program's hears of it. A function of Lean's own library is machine code in both, and both say of its recursion that the stack is over.
#[test]
fn a_recursion_too_deep_for_the_stack_ends_as_in_stock_lean() {
    let (Some(toolchain), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-deep-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let write = |name: &str, text: &str| std::fs::write(dir.0.join(name), text).unwrap();
    write("A.lean", FILE);
    write(
        "Eval.lean",
        "partial def f (n : Nat) : Nat := 1 + f (n + 1)\n#eval f 0\n#eval 5\n",
    );
    // (`Nat.repr` of the elaborator's own terms, nested deeper than the stack is)
    write(
        "Own.lean",
        "import Lean\ndef e := (List.range 1000000).foldl (fun e _ => Lean.mkApp (.bvar 0) e) (.bvar 0)\n#eval e.instantiate1 (.bvar 1) == e\n",
    );
    let stock = stock.join("bin/lean");
    // (each run's crash is its own: the full check, which counts those of a test as its failures, doesn't hear of it)
    let command = |lean: Option<&Path>, args: &[&str]| {
        let mut c = match lean {
            Some(stock) => Command::new(stock),
            None => slean_test_env::slean_tool(&toolchain, "lean"),
        };
        c.current_dir(&dir.0)
            .env("SLEAN_INTERNAL_CRASHES", dir.0.join("crashes.txt"));
        c.arg("--tstack=8192").args(args);
        c
    };
    let run = |how: &'static str| vec!["--run", "A.lean", how];
    let cases = [
        run("alone"),
        run("through a closure"),
        run("with a handler"),
        [run("with a file"), vec!["file.txt"]].concat(),
        run("in a task"),
        run("not at all"),
        vec!["Eval.lean"],
        vec!["Own.lean"],
    ];
    let mut deep = 0;
    for args in cases {
        let file = dir.0.join("file.txt");
        let ends = |lean: Command| {
            let _ = std::fs::remove_file(&file);
            (ends(lean), std::fs::read_to_string(&file).ok())
        };
        let mut in_stock = ends(command(Some(&stock), &args));
        // (On Windows official Lean doesn't always end here in the same way: of three runs on Jan 1, 2027 two said this and aborted, and one ended with an access violation and said nothing.)
        let over = (slean_test_env::ABORTED, String::new(), OVER.to_string());
        if cfg!(windows) && args == ["Own.lean"] && in_stock.0.2.is_empty() {
            assert_ne!(in_stock.0.0, Some(0), "{args:?}");
            in_stock.0 = over;
        }
        deep += usize::from(
            in_stock
                .0
                .2
                .contains("deep recursion was detected at 'interpreter'"),
        );
        for threshold in ["1", "4000000000"] {
            let mut lean = command(None, &args);
            lean.env("SLEAN_TUNE", format!("jit-threshold={threshold}"));
            assert_eq!(ends(lean), in_stock, "{args:?}, from {threshold} calls on");
        }
    }
    assert_eq!(deep, 6);
}

/// spec 010 FR103: no command of a file is elaborated inside of the one before it, however many there are: what that one was given would stay
/// on the stack, and in memory, to the end of the file. (Until Dec 28, 2026 a stack of 2 MB was enough for 2,400 commands.)
#[test]
fn a_file_of_many_commands_takes_no_more_of_the_stack() {
    let Some(toolchain) = slean_test_env::slean_toolchain() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-many-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let many = (0..4000).map(|i| format!("axiom a{i} : True\n"));
    std::fs::write(dir.0.join("Many.lean"), many.collect::<String>()).unwrap();
    let mut lean = slean_test_env::slean_tool(&toolchain, "lean");
    lean.args(["--tstack=2048", "-j2", "Many.lean"])
        .current_dir(&dir.0);
    lean.env("SLEAN_INTERNAL_CRASHES", dir.0.join("crashes.txt"));
    assert_eq!(ends(lean), (Some(0), String::new(), String::new()));
}
