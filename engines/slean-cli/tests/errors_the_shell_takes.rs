//! spec 010 FR112: an error of code that Lean interprets, which nothing on its way catches, ends `lean` as it ends stock Lean's: on the thread of
//! its shell with exit code 1 and everything that was said before, in a task by a signal. On slean's toolchain.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory of the test's own, gone when it drops.
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `lean` prints what a command says on the thread of its shell, and a term by the user's own functions for that: this one fails as the
/// name's says.
fn printer(fails: &str) -> String {
    format!(
        "import Lean
open Lean PrettyPrinter Delaborator
#print \"above\"
#eval (IO.println \"printed above\" : IO Unit)
def thing (n : Nat) : Nat := n
@[extern \"no_such_symbol_anywhere\"] opaque missing (n : Nat) : Nat
partial def deep (n : Nat) : Nat := 1 + deep (n + 1)
def pick : Nat → Delab | => `(1)
@[delab app.thing] def delabThing : Delab := {fails}
#print \"the one before\"
#check thing 1
#print \"below\"
"
    )
}

/// A module whose extension has a thunk in its file, made only as the file is written, that `makes` its value.
fn module(makes: &str) -> String {
    format!(
        "import Ext
open Lean Elab Command
@[extern \"no_such_symbol_anywhere\"] opaque missing (n : Nat) : Nat
partial def deep (n : Nat) : Nat := 1 + deep (n + 1)
#print \"above\"
run_cmd modifyEnv (lazyExt.addEntry · (Thunk.mk fun _ => {makes}))
#print \"below\"
"
    )
}

/// How a run ends: its exit code ([`slean_test_env::ABORTED`] where it aborts), all that it prints, the first line that it says of errors, and whether
/// it has written the file `made`.
type Ends = (Option<i32>, String, String, bool);

/// Whether two runs end alike. One that aborts has printed what the shell's thread came to by then, of what the commands above have to say, which is `above`: nothing in the runs on Linux, all of it in one on a Mac.
fn are_alike(a: &Ends, b: &Ends, above: Option<&str>) -> bool {
    let printed = match above {
        Some(above) => [a, b].iter().all(|ends| above.starts_with(&ends.1)),
        None => a.1 == b.1,
    };
    printed && (a.0, &a.2, a.3) == (b.0, &b.2, b.3)
}

fn ends(mut lean: Command, made: &Path) -> Ends {
    let _ = std::fs::remove_file(made);
    let out = lean.output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    let first = said.lines().find(|l| !l.is_empty()).unwrap_or_default();
    let printed = String::from_utf8_lossy(&out.stdout).into_owned();
    (out.status.code(), printed, first.to_string(), made.exists())
}

/// spec 010 FR112: whether slean interprets the function that fails or has compiled it just in time, on the shell's thread and in a task.
#[test]
fn an_error_that_nothing_catches_ends_lean_as_it_ends_stock_leans() {
    let (Some(toolchain), Some(stock)) = (
        slean_test_env::slean_toolchain(),
        slean_test_env::stock_lean(),
    ) else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("slean-shell-takes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dir = Dir(dir);
    let write = |name: &str, text: &str| std::fs::write(dir.0.join(name), text).unwrap();
    write(
        "Ext.lean",
        "import Lean
open Lean
initialize lazyExt : SimplePersistentEnvExtension (Thunk Nat) Nat ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s _ => s + 1
    addImportedFn := fun a => a.foldl (fun s b => s + b.size) 0
    toArrayFn := fun l => l.toArray }
",
    );
    // (what one prints of an error on the shell's thread, and what the C++ runtime says of one that nothing catches)
    let missing = "Could not find native implementation of external declaration 'missing'";
    let deep = "deep recursion was detected at 'interpreter'";
    let files = [
        (
            "pattern",
            printer("pick 0"),
            false,
            Some(1),
            "unreachable code",
        ),
        (
            "missing",
            printer("do if missing 1 == 3 then failure else `(1)"),
            false,
            Some(1),
            missing,
        ),
        (
            "deep",
            printer("do if deep 0 == 3 then failure else `(1)"),
            false,
            Some(1),
            deep,
        ),
        // (with the message for the pattern alone)
        ("right", printer("do `(1)"), false, Some(1), ""),
        // (a message that is made as it is printed)
        (
            "lazy",
            printer("failure")
                + "run_cmd logInfo (.ofLazy (fun _ => return .mk (α := MessageData) m!\"{missing 1}\") (fun _ => false))\n",
            false,
            Some(1),
            missing,
        ),
        (
            "macro",
            printer("failure")
                + "syntax (name := oneK) \"one!\" : term\n@[macro oneK] def expandOne : Macro | => `(1)\n#eval one!\n",
            false,
            slean_test_env::ABORTED,
            "libc++abi: terminating due to uncaught exception of type lean::exception: unreachable code",
        ),
        (
            "written",
            module("missing 1"),
            true,
            Some(1),
            "failed to write 'made.olean': Could not find native implementation of external declaration 'missing'",
        ),
        ("written_deep", module("deep 0"), true, Some(1), deep),
        ("written_right", module("7"), true, Some(0), ""),
    ];
    let made = dir.0.join("made.olean");
    // (each run's crash is its own: the full check, which counts those of a test as its failures, doesn't hear of it)
    let command = |of_slean: bool, args: &[&str]| {
        let mut c = match of_slean {
            false => Command::new(stock.join("bin/lean")),
            true => slean_test_env::slean_tool(&toolchain, "lean"),
        };
        c.current_dir(&dir.0)
            .env("LEAN_PATH", &dir.0)
            .env("SLEAN_INTERNAL_CRASHES", dir.0.join("crashes.txt"));
        c.arg("--tstack=8192").args(args);
        c
    };
    let mut wrong = Vec::new();
    for of_slean in [false, true] {
        let ext = command(of_slean, &["-o", "Ext.olean", "Ext.lean"]).output();
        let ext = ext.unwrap();
        assert!(ext.status.success(), "{ext:?}");
        for (name, text, is_module, code, says) in &files {
            let file = format!("{name}.lean");
            write(&file, text);
            let mut args = vec![file.as_str()];
            if *is_module {
                args = vec!["-o", "made.olean", &file];
            }
            let in_stock = ends(command(false, &args), &made);
            // (the last command is the one that it aborts in)
            let above = (*code == slean_test_env::ABORTED).then(|| {
                let (above, _) = text.trim_end().rsplit_once('\n').expect("more than a line");
                write(&file, above);
                let above = ends(command(false, &args), &made).1;
                write(&file, text);
                above
            });
            if !of_slean {
                // (that the case is the one that it's called)
                let is_so = in_stock.0 == *code
                    && in_stock.2.starts_with(says)
                    && above.as_ref().unwrap_or(&in_stock.1).contains("above")
                    && in_stock.3 == (*is_module && *code == Some(0));
                assert!(is_so, "stock Lean on {name}: {in_stock:?}");
                continue;
            }
            for threshold in ["1", "4000000000"] {
                let mut lean = command(true, &args);
                lean.env("SLEAN_TUNE", format!("jit-threshold={threshold}"));
                let in_slean = ends(lean, &made);
                if !are_alike(&in_slean, &in_stock, above.as_deref()) {
                    wrong.push(format!(
                        "{name}, from {threshold} calls on:\n{in_slean:?}\nwhere stock Lean has\n{in_stock:?}"
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}
